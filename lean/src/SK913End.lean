import SK912End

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


open Finset Sensor WindowPrice
variable {D : Type} [Fintype D] {n : ℕ} (I : D → Band) (g : Factor)
set_option maxHeartbeats 4500000
set_option maxRecDepth 26000


def height913 (i : D) (x : Shell901 D n) : Simplex901 D (n+1) :=
  ⟨x.val + axis904 i 1,by rw [step904,x.property]⟩

def extend913 (x : Simplex901 D n) : Simplex901 D (n+1) :=
  ⟨x.val,x.property.trans (Nat.le_succ _)⟩

theorem heightInj913 (i : D) : Function.Injective (height913 (n:=n) i) := by
  intro x y h
  exact Subtype.ext (add_right_cancel (show x.val + axis904 i 1 = y.val + axis904 i 1 from
    congrArg (fun z : Simplex901 D (n+1) => z.val) h))

theorem fixed913
    (hs : Function.Injective (fun z : D × Simplex901 D (n+1) => (slot905 I g z.2.val z.1).lo))
    (k : ℕ) : Function.Injective (fun c : Column911 D n => edge912 I g 0 c k) := by
  intro c d h
  by_cases hk : k ≤ n
  · simp only [edge912,ite_eq_left hk,zero_mul,add_zero,div_one] at h
    have he := @hs (c.1,extend913 (place911 c k)) (d.1,extend913 (place911 d k)) h
    apply identify911 k
    exact Prod.ext (congrArg (fun z : D × Simplex901 D (n+1) => z.1) he)
      (Subtype.ext (congrArg (fun z : D × Simplex901 D (n+1) => z.2.val) he))
  simp only [edge912,ite_eq_right hk,join905] at h
  have he := @hs (c.1,height913 c.1 c.2) (d.1,height913 d.1 d.2) h
  have h₁ : c.1 = d.1 := congrArg (fun z : D × Simplex901 D (n+1) => z.1) he
  refine Prod.ext h₁ (heightInj913 d.1 ?_)
  rw [← h₁]
  have h₂ : height913 c.1 c.2 = height913 d.1 d.2 := congrArg Prod.snd he
  exact h₂.trans (congrArg (fun i => height913 i d.2) h₁.symm)

theorem separate913
    (hs : Function.Injective (fun z : D × Simplex901 D (n+1) => (slot905 I g z.2.val z.1).lo)) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ k : Fin (n+2), Function.Injective
      (fun c : Column911 D n => edge912 I g t c k.val) := by
  refine eventually_all.mpr fun k => ?_
  have he (c d : Column911 D n) : ∀ᶠ t in 𝓝[>] (0:ℝ),
      edge912 I g t c k.val = edge912 I g t d k.val → c = d := by
    by_cases h : c = d
    · exact Eventually.of_forall fun _ _ => h
    have hn : edge912 I g 0 c k.val ≠ edge912 I g 0 d k.val := fun e => h (fixed913 I g hs k.val e)
    filter_upwards [((continuity912 I g c k.val).sub (continuity912 I g d k.val)).eventually_ne
      (sub_ne_zero.mpr hn)] with t ht
    exact fun e => (ht (sub_eq_zero.mpr e)).elim
  filter_upwards [eventually_all.mpr fun c => eventually_all.mpr (he c)] with t ht
  exact fun {c d} h => ht c d h

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.height913
#print axioms Erdos366.Skeleton.Neutral.extend913
#print axioms Erdos366.Skeleton.Neutral.heightInj913
#print axioms Erdos366.Skeleton.Neutral.fixed913
#print axioms Erdos366.Skeleton.Neutral.separate913
