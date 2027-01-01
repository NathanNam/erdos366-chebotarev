import SK1551Current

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


open Global366.GainLink.Packet Global366.GainLink Global366.RealLocal Finset
set_option maxHeartbeats 5600000
set_option maxRecDepth 18000

variable (p₀ : ℕ → ℕ) {cap W : ℝ} (t : List (Move1493Wide d G cap))
   (q : Array1497Wide d p₀ t W) (i : Move1493Wide d G cap)
   (z : Fin q.p.A × Fin (Count d))

def observed1554 (b : Fin (batch G)) (y : (XZ d q.p).Ω) : 𝓞 E :=
  signal (XZ d q.p) z.1 b (i.M z.2) y

omit [IsGalois ℚ E] in
theorem expand1554 (b : Fin (batch G)) (y : (XZ d q.p).Ω) :
    observed1554 d p₀ t q i z b y =
      ∑ x : Fin q.p.A × Alphabet d, coefficient1551 d p₀ t q i z x *
        (XZ d q.p).value x.1 b x.2 y := by
  rw [Fintype.sum_prod_type]
  unfold observed1554 signal
  refine sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
  exact (mul_assoc (q.p.mix z.1 a) (i.M z.2 c) ((XZ d q.p).value a b c y)).symm

omit [IsGalois ℚ E] in
theorem restrict1554 {k : ℕ} (D : 𝓞 E) (f : Fin k → Fin q.p.A × Fin (Count d))
    (w : Fin k → 𝓞 E) (s : Fin q.p.A × Alphabet d → Prop) [DecidablePred s]
    (ho : ∀ x, ¬s x → D * coefficient1551 d p₀ t q i z x =
      ∑ l, w l * coefficient1551 d p₀ t q i (f l) x)
    (b : Fin (batch G)) (y : (XZ d q.p).Ω) :
    D * observed1554 d p₀ t q i z b y =
      (∑ l, w l * observed1554 d p₀ t q i (f l) b y) +
      ∑ x ∈ univ.filter s, (D * coefficient1551 d p₀ t q i z x -
        ∑ l, w l * coefficient1551 d p₀ t q i (f l) x) * (XZ d q.p).value x.1 b x.2 y := by
  rw [add_comm, ← sub_eq_iff_eq_add]
  simp only [expand1554, mul_sum]
  rw [show (∑ l, ∑ x : Fin q.p.A × Alphabet d, w l *
      (coefficient1551 d p₀ t q i (f l) x * (XZ d q.p).value x.1 b x.2 y)) =
      ∑ x : Fin q.p.A × Alphabet d, ∑ l, w l *
      (coefficient1551 d p₀ t q i (f l) x * (XZ d q.p).value x.1 b x.2 y) from sum_comm]
  rw [← sum_sub_distrib, sum_filter]
  refine sum_congr rfl fun x _ => ?_
  simp only [← mul_assoc, ← sum_mul, ← sub_mul]
  by_cases hx : s x
  · rw [ite_eq_left hx]
  · rw [ite_eq_right hx, ho x hx, sub_self, zero_mul]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.observed1554
#print axioms Erdos366.Skeleton.Neutral.expand1554
#print axioms Erdos366.Skeleton.Neutral.restrict1554
