import SK175Selected
import OAI.NumberTheory.Beal.ProbeCalculus.Tuples

namespace Erdos366.Skeleton.Neutral
open scoped Classical Topology
open NumberField Filter OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.ProbeCalculus
open Erdos366.Skeleton.Depths Erdos366.Skeleton.Calibration
open Global366 Global366.SlotEnergy
open Erdos366.LeafScale
attribute [local instance] Erdos366.Columns.library_profiles
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 8200

variable {E : Type} [Field E] [NumberField E] [IsGalois ℚ E] {x y : E}
  {P S L : Type} [Fintype P] [Fintype S] [Fintype L] {n G : ℕ}
  (d : Presentation x y P S L n)


variable {ι : Type} {u : Ultrafilter ι} {L : Series u}
  {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
  {A : Env X} {B : Env Y}
  (R : Read L (fun _ => A)) (S T : Read L (fun _ => B))

/-- Independent old and fresh readings. -/
abbrev prior213 : Read L (fun _ => A.prod B) := R.prod S

/-- The observed integral row plus a fresh multiple. -/
def plus213 (U : X → 𝓞 E) (z : Y → 𝓞 E) (p : ℕ) (v : X × Y) : 𝓞 E :=
  U v.1 + (p : 𝓞 E) * z v.2

/-- Any old tap remains readable in the independent product. -/
theorem left213 {F : Type} (U : X → F) (a : ℝ)
    (hU : Read.tap (up a) (fun _ => U) ≤ R) :
    Read.tap (up a) (fun _ v => U v.1) ≤ prior213 R S := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  exact (World.sees_tap.mp ((World.sees_prod.mp hx).1.mono hU)).2

omit [IsGalois ℚ E] [NumberField E] in
/-- Both bottom observations supply the bottom of the noisy row. -/
theorem bottom213 (U : X → 𝓞 E) (z : Y → 𝓞 E) (p : ℕ) (a : ℝ)
    (hU : Read.tap (up a) (fun _ => U) ≤ R)
    (hz : Read.tap (up a) (fun _ => z) ≤ S) :
    Read.tap (up a) (fun _ => plus213 U z p) ≤ prior213 R S := by
  refine Read.le_iff.mpr fun W x hx => World.sees_tap.mpr ⟨hx.assigns,?_⟩
  obtain ⟨hr,hs⟩ := World.sees_prod.mp hx
  exact (World.sees_tap.mp (hr.mono hU)).2.map₂ (World.sees_tap.mp (hs.mono hz)).2
    (fun _ t v => t + (p : 𝓞 E)*v)

omit [IsGalois ℚ E] [NumberField E] in
/-- An auxiliary observation of z at the higher depth recovers the
old row by subtraction. It will only be used on the decoupling side. -/
theorem recoverNoise213 (U : X → 𝓞 E) (z : Y → 𝓞 E) (p : ℕ) (b : ℝ) :
    (R ⊔ Read.tap (up b) (fun _ => U)).left (fun _ => B) ≤
      (prior213 R S ⊔ Read.tap (up b) (fun _ => plus213 U z p)) ⊔
        (Read.tap (up b) (fun _ => z) : Read L (fun _ => B)).right (fun _ => A) := by
  refine Read.le_iff.mpr fun W x hx => World.sees_left.mpr ⟨hx.assigns,?_⟩
  obtain ⟨h,hz⟩ := World.sees_sup.mp hx
  obtain ⟨h₀,hv⟩ := World.sees_sup.mp h
  have hr := (World.sees_prod.mp h₀).1
  refine World.sees_sup.mpr ⟨hr,World.sees_tap.mpr ⟨hr.assigns,?_⟩⟩
  have h' := (World.sees_tap.mp hv).2.map₂
    (World.sees_tap.mp (World.sees_right.mp hz).2).2
    (fun _ t v => t - (p : 𝓞 E)*v)
  simpa only [plus213,add_sub_cancel_right] using h'

omit [IsGalois ℚ E] [NumberField E] in
/-- A single noisy observation must pay for both the original row
increment and all decoded fresh readings, above the independent priors. -/
theorem noise213 (U : X → 𝓞 E) (z : Y → 𝓞 E) (p : ℕ) (b : ℝ)
    (hT : T.right (fun _ => A) ≤ prior213 R S ⊔ Read.tap (up b) (fun _ => plus213 U z p)) :
    (R ⊔ Read.tap (up b) (fun _ => U)).cost - R.cost + ((S ⊔ T).cost - S.cost) ≤
      (prior213 R S ⊔ Read.tap (up b) (fun _ => plus213 U z p)).cost - (prior213 R S).cost := by
  rw [sub_add_sub_comm,prior213,Read.prod_cost]
  refine sub_le_sub ?_ le_rfl
  refine Read.cost_decouple ?_ (Read.tap (up b) (fun _ => z)) (recoverNoise213 R S U z p b)
  refine Read.le_iff.mpr fun W x hx => World.sees_right.mpr ⟨hx.assigns,?_⟩
  have hs := (World.sees_prod.mp (World.sees_sup.mp hx).1).2
  exact World.sees_sup.mpr ⟨hs,(World.sees_right.mp (hx.mono hT)).2⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.prior213
#print axioms Erdos366.Skeleton.Neutral.plus213
#print axioms Erdos366.Skeleton.Neutral.left213
#print axioms Erdos366.Skeleton.Neutral.bottom213
#print axioms Erdos366.Skeleton.Neutral.recoverNoise213
#print axioms Erdos366.Skeleton.Neutral.noise213
