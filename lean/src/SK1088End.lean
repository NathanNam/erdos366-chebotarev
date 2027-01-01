import SK1087End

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


open Real Finset
attribute [local instance] Cone.costs
set_option maxHeartbeats 1200000
variable {X D : Type} [Finite X] [Nonempty X] [Fintype D] {B : Type}
    [Field B] [CharZero B] {p : Nat.Primes} (L : LocalModel B p) (A : Env X)
    (c : Body L.lab X) (z : D → X → B) (H : ℝ) (f : D → ℕ → ℝ)

def short1088 (n : ℕ) :=
  c + ∑ i, (cut1086 L.lab (z i) n (f i)).atSite (up H)

def error1088 (a d : D → ℝ) (H b : ℝ) :=
  ∑ i, boseCost (dist (up (a i)) (up H)) (b*d i)

theorem both1088 (a d : D → ℝ) {b : ℝ} (hb : 0 < b) (hd : ∀ i, 0 < d i)
    (hc : c.Sep)
    (hz : ∀ i x, L.av (z i x) ≤ exp (-(d i/b)))
    (ht : ∀ i, c + Body.tap _ (up (a i)) (z i) = c)
    (h : ∀ i, f i 0 = 0) (hm : ∀ i, Monotone (f i)) :
    (short1088 L c z H f (last999 b)).cost A ≤ (pile1084 L c z H f).cost A ∧
    (pile1084 L c z H f).cost A ≤
      (short1088 L c z H f (last999 b)).cost A + error1088 a d H b := by
  have hi (i : D) (x : X) : L.lab.av (z i x) ≤ 1 :=
    (hz i x).trans (exp_le_one_iff.mpr (neg_nonpos.mpr (div_pos (hd i) hb).le))
  constructor
  · refine Costs.cost_mono A (hc.add_right _) (hc.add_right _) (add_le_add le_rfl ?_)
    refine sum_le_sum fun i _ => Leg.atSite_mono ?_ _
    exact (sandwich1086 L.lab (z i) (last999 b) (f i) (hi i) (h i) (hm i)).1
  · refine Body.FrameLE.cost ?_ A (hc.add_right _) (hc.add_right _)
    exact Body.frameLE_context_sum univ c
      (f:=fun i => (Leg.series L.lab (z i) (f i)).atSite (up H))
      (g:=fun i => (cut1086 L.lab (z i) (last999 b) (f i)).atSite (up H))
      (e:=fun i => boseCost (dist (up (a i)) (up H)) (b*d i))
      (fun i _ => wire1087 hb (hd i) (hz i) (h i) (hm i) c _ _ (ht i))

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.short1088
#print axioms Erdos366.Skeleton.Neutral.error1088
#print axioms Erdos366.Skeleton.Neutral.both1088
