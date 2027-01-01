import SK393Ball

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
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ) (hv : IsNonarchimedean v)
set_option maxHeartbeats 4200000

def safe393 (w : Raw337 K) : Prop := v w.x ≤ 1 ∧ v w.u ≤ 1 ∧ v w.v ≤ 1

def guard393 (D p q : K) : Prop :=
  v p ≤ 1 ∧ v q ≤ 1 ∧ v D * (v p * v q) ≤ 1

include hv

theorem input393 {D p q : K} {w : Raw337 K} (hw : safe393 v w) (hg : guard393 v D p q) :
    safe393 v (twist337 p q w) ∧ v ((1-D)*(twist337 p q w).x) ≤ 1 := by
  have hp := product393 v hg.1 hg.2.1
  have hm : v ((1-D)*(p*q)) ≤ 1 := by
    rw [sub_mul,one_mul]
    refine sub393 v hv hp ?_
    rw [map_mul,map_mul]
    exact hg.2.2
  refine ⟨⟨product393 v hp hw.1,product393 v hg.1 hw.2.1,
    product393 v hg.2.1 hw.2.2⟩,?_⟩
  change v ((1-D)*(p*q*w.x)) ≤ 1
  rw [← mul_assoc]
  exact product393 v hm hw.1

theorem step393 {D p q c C t h H k B : K} {w : Raw337 K}
    (hw : safe393 v w) (hg : guard393 v D p q)
    (hc : v c ≤ 1) (hC : v C ≤ 1) (ht : v t ≤ 1)
    (hh : v h ≤ 1) (hH : v H ≤ 1) (hk : v k ≤ 1) (hB : v B ≤ 1)
    (n : ℕ) : safe393 v (step337 n D c C t h H k B (twist337 p q w)) := by
  obtain ⟨⟨hx,hu,hw'⟩,hn⟩ := input393 v hv hw hg
  exact ⟨product393 v (poly393 v hv hc hx n) (add393 v hv hx hC),
    product393 v ht (adjust393 v hv hc hx (add393 v hv hu hh) hB hn n),
    product393 v ht (adjust393 v hv hc hx (add393 v hv hw' hk) hH hn n)⟩

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.safe393
#print axioms Erdos366.Skeleton.Neutral.guard393
#print axioms Erdos366.Skeleton.Neutral.input393
#print axioms Erdos366.Skeleton.Neutral.step393
