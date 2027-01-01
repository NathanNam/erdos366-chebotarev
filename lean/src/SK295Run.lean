import SK295Link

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


open Finset
open scoped BigOperators
local notation "size[" n "]" => 2*((n:ℕ)+1)
set_option maxHeartbeats 8200000
variable {m : ℕ} {ω : ℂ} (hw : IsPrimitiveRoot ω size[m])

/-- The head is applied last. Each link has its own independent
rotation, with the same primitive root throughout the list. -/
def run295 (s : State294) : (ds : List Link295) →
    (Fin ds.length → Fin size[m]) → State294
  | [],_ => s
  | d::ds,p => act295 hw d (run295 s ds (fun i => p i.succ)) (p 0)

def charge295 (ds : List Link295) := (ds.map toll295).sum

def overhead295 (m : ℕ) (ds : List Link295) :=
  (ds.map (fun d => factor295 d m)).prod

theorem overhead_ge295 (ds : List Link295) (m : ℕ) : 1 ≤ overhead295 m ds := by
  induction ds with
  | nil => exact le_rfl
  | cons d ds ih => exact one_le_mul_of_one_le_of_one_le (factor_ge295 d m) ih

theorem overhead_limit295 (ds : List Link295) :
    Tendsto (fun m => overhead295 m ds) atTop (𝓝 1) := by
  induction ds with
  | nil => exact tendsto_const_nhds
  | cons d ds ih =>
    have h := (factor_limit295 d).mul ih
    rw [mul_one] at h
    exact h

theorem split295 {Y : Type} [Fintype Y] {n : ℕ}
    (f : (Fin (n+1) → Y) → ℝ) :
    (𝔼 p, f p) = 𝔼 t : Fin n → Y, 𝔼 j : Y, f (Fin.cons j t) := by
  let e := Fin.consEquiv (n:=n) (fun _ => Y)
  refine (Fintype.expect_equiv e (fun v => f (e v)) f (fun _ => rfl)).symm.trans ?_
  rw [← univ_product_univ,expect_product,expect_comm]
  rfl

theorem list295 (s : State294) (ds : List Link295) :
    (𝔼 p, value294 (run295 hw s ds p)) ≤
      overhead295 m ds * (value294 s + charge295 ds) := by
  have : NeZero (2*(m+1)) := ⟨by omega⟩
  induction ds with
  | nil =>
    simp [run295,overhead295,charge295]
  | cons d ds ih =>
    refine (split295 (n:=ds.length) (Y:=Fin size[m]) (fun p => value294 (run295 hw s (d::ds) p))).le.trans ?_
    have hh : ∀ t : Fin ds.length → Fin size[m],
        (𝔼 j : Fin size[m], value294 (run295 hw s (d::ds) (Fin.cons j t))) ≤
        factor295 d m * (value294 (run295 hw s ds t) + toll295 d) := by
      intro t
      simpa only [run295,Fin.cons_zero,Fin.cons_succ] using one295 hw d (run295 hw s ds t)
    refine (expect_le_expect (fun t _ => hh t)).trans ?_
    rw [← mul_expect,expect_add_distrib,Fintype.expect_const]
    change _ ≤ factor295 d m * overhead295 m ds * (value294 s + (toll295 d + charge295 ds))
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (zero_le_one.trans (factor_ge295 d m))
    nlinarith only [ih,mul_le_mul_of_nonneg_right (overhead_ge295 ds m) (toll_nonneg295 d)]


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.run295
#print axioms Erdos366.Skeleton.Neutral.charge295
#print axioms Erdos366.Skeleton.Neutral.overhead295
#print axioms Erdos366.Skeleton.Neutral.overhead_ge295
#print axioms Erdos366.Skeleton.Neutral.overhead_limit295
#print axioms Erdos366.Skeleton.Neutral.split295
#print axioms Erdos366.Skeleton.Neutral.list295
