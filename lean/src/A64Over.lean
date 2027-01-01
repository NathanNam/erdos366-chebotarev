import A64Ann
import OAI.NumberTheory.Beal.Jets.Over

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.ProbeCalculus OAI.NumberTheory.Beal.Cone Erdos366.Columns
variable {ι : Type} {u : Ultrafilter ι} {L : Series u} {I : Sector}
variable {X : ι → Type} [∀ i, Finite (X i)] [∀ i, CommRing (X i)]
variable {R : Type} [CommRing R]
variable (φ : R →+* GermRing u.toFilter X)

open NumberField
variable (E : Type) [Field E] [NumberField E]
abbrev tensorRing (E : Type) [Field E] [NumberField E] (X : ι → Type)
    [∀ i, CommRing (X i)] (i : ι) := Over E (X i)

def extend : Over E R →+* GermRing u.toFilter (tensorRing E X) :=
  Over.lift ((GermRing.map (fun _ => Over.l)).comp φ)
    ((GermRing.mk _).comp (RingHom.pi fun _ => Over.r))

omit [∀ i, Finite (X i)] in
theorem extend_left (a : R) :
    extend φ E (Over.l a) = GermRing.map (fun _ => Over.l) (φ a) :=
  Over.lift_l _ _ _

omit [∀ i, Finite (X i)] in
theorem extend_right (b : 𝓞 E) :
    extend φ E (Over.r b) = GermRing.mk _ (fun _ => Over.r b) :=
  Over.lift_r _ _ _

omit [∀ i, Finite (X i)] in
theorem coord_eval (a : Over E R) :
    ∃ y : ∀ i, Over E (X i), GermRing.mk _ y = extend φ E a ∧
      ∀ d : Over.Ix E, GermRing.mk _ (fun i => Over.proj d (y i)) = φ (Over.proj d a) := by
  let Good (x : Over E R) := ∃ y : ∀ i, Over E (X i), GermRing.mk u.toFilter y = extend φ E x ∧
      ∀ d : Over.Ix E, GermRing.mk _ (fun i => Over.proj d (y i)) = φ (Over.proj d x)
  have h (b : R) (c : 𝓞 E) : Good (Over.l b * Over.r c) := by
    obtain ⟨z,hz⟩ := GermRing.surj _ (φ b)
    refine ⟨fun i => Over.l (z i) * Over.r c,?_,?_⟩
    · rw [map_mul,extend_left,extend_right,← hz,GermRing.map_mk,← map_mul]
      rfl
    · intro d
      simp only [Over.proj_l_mul,Over.proj_r,map_mul,map_intCast,← hz]
      rw [← map_intCast (GermRing.mk (X := X) u.toFilter),← map_mul]
      rfl
  have plus {b c : Over E R} (hb : Good b) (hc : Good c) : Good (b+c) := by
    obtain ⟨y,hy,hy'⟩ := hb
    obtain ⟨z,hz,hz'⟩ := hc
    refine ⟨y+z,by rw [map_add,map_add,hy,hz],fun d => ?_⟩
    rw [map_add,map_add,← hy',← hz',← map_add]
    exact congrArg (GermRing.mk _) (funext fun _ => map_add _ _ _)
  have hsum (S : Finset (Over.Ix E)) : Good (∑ d ∈ S, Over.l (Over.proj d a) * Over.r (Over.basis E d)) := by
    classical
    induction S using Finset.induction_on with
    | empty =>
      rw [Finset.sum_empty]
      simpa using h 0 0
    | insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact plus (h _ _) ih
  have ha := hsum Finset.univ
  rw [Over.sum] at ha
  exact ha

end
end Erdos366.Action
