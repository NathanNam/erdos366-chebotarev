import SK1703End
import SK1702Row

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


open Finset Erdos366.Skeleton.BasisUse Erdos366.BatchGate Erdos366.RingGate
open scoped NumberField BigOperators
omit [IsGalois ℚ E]
set_option maxHeartbeats 850000
set_option maxRecDepth 13000
variable {m : ℕ} {A B Ω : Type} [Fintype A] [Fintype B]
  (C : Matrix (Fin m) A (𝓞 E)) (D : Matrix (Fin m) B (𝓞 E))
  (X : A → 𝓞 E) (Y : B → 𝓞 E)

omit [NumberField E] in
theorem split1710 {K : Type} [CommRing K] (φ : 𝓞 E →+* K) (c : Fin m → K) :
    (∑ i, c i * φ ((∑ x, C i x * X x) + ∑ y, D i y * Y y)) =
    (∑ x, (∑ i, c i * φ (C i x)) * φ (X x)) +
      ∑ y, (∑ i, c i * φ (D i y)) * φ (Y y) := by
  simp only [map_add,map_sum,map_mul,mul_add,sum_add_distrib,sum_mul,mul_sum,mul_assoc]
  exact congrArg₂ (· + ·) sum_comm sum_comm

omit [Fintype A] [Fintype B] in
theorem integral1710 {p : ℕ} {b : Fin m → E} (hb : ∀ i, safe p (b i)) (x : A) :
    (∑ i, b i * (C i x : E)) ∈ integral1664 E p := by
  exact (integral1664 E p).sum_mem fun i _ =>
    (integral1664 E p).mul_mem (safe1664 (hb i)) (int1664 p (C i x))

theorem jetSplit1710 {p : ℕ} (hp : p.Prime) (r : ℕ) {b : Fin m → E}
    (hb : ∀ i, safe p (b i)) :
    (∑ i, red1664 hp r (b i) * modO (p^r) ((∑ x, C i x * X x) + ∑ y, D i y * Y y)) =
    (∑ x, red1664 hp r (∑ i, b i * (C i x : E)) * modO (p^r) (X x)) +
      ∑ y, red1664 hp r (∑ i, b i * (D i y : E)) * modO (p^r) (Y y) := by
  have hz := fun i => safe1664 (hb i)
  simp_rw [row1664 hp r hz C,row1664 hp r hz D]
  exact split1710 C D X Y (modO (p^r)) (fun i => red1664 hp r (b i))

theorem residueSplit1710 (v : FinPlace E) (b : Fin m → rf186 v) :
    (∑ i, b i * residueMap v ((∑ x, C i x * X x) + ∑ y, D i y * Y y)) =
    (∑ x, (∑ i, b i * residueMap v (C i x)) * residueMap v (X x)) +
      ∑ y, (∑ i, b i * residueMap v (D i y)) * residueMap v (Y y) := by
  exact split1710 C D X Y (residueMap v) b

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.split1710
#print axioms Erdos366.Skeleton.Neutral.integral1710
#print axioms Erdos366.Skeleton.Neutral.jetSplit1710
#print axioms Erdos366.Skeleton.Neutral.residueSplit1710
