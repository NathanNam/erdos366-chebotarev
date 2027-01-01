import SK212General
import SK212Fixed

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


open Global366.GainLink.Packet
open scoped BigOperators
variable {K I J : Type} [Fintype K] [Fintype I] [Fintype J]
  (r : Readings E (Alphabet d) G) (p₀ : ℕ → ℕ) (pr : Finset Nat.Primes)
  (l : ℕ) (M : Rows d) (word : Fin r.A ≃ (K → I)) (W₀ : ℝ)
  (D : Mesh) (m : ℕ) (q : K → I → Profile J)
  (A : K → Matrix (Fin (Fintype.card I)) I (𝓞 E))
  (ord : K → I ≃ Fin (Fintype.card I)) (Z : Finset I)

def widths212 (D₀ : ℝ) (k : K) : I → ℝ := weight212 D m (q k) (A k) (ord k) Z D₀

omit [IsGalois ℚ E] [Fintype K] in
/-- Factor cancellation on every remaining position. No restriction
that the letter type I be the selected alphabet. -/
theorem sums212 (D₀ : ℝ)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec) (k : K) :
    (∑ i, widths212 D m q A ord Z D₀ k i) =
      -(Module.finrank ℚ E : ℝ) * D₀ * Z.card :=
  balance212 D m (q k) (A k) (ord k) Z D₀ (hq k) (hl k) (hA k)

omit [IsGalois ℚ E] in
/-- Compute the prediction difference of two genuine bases. Its
normalization is a sum at the chosen position and a mean elsewhere. -/
theorem prediction212 (hm : Function.Bijective M.mulVec) (M₀ : Rows d)
    (hm₀ : Function.Bijective M₀.mulVec) (h : Fin (Count d) → ℝ)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec)
    (hw : ∀ a, r.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0) :
    let w := widths212 D m q A ord Z (reserveDepth d p₀ G)
    (∑ a, ∑ j,
      ((r.floor a + h j) * (commonWidth187 E pr l word W₀ w a + selectedWidth187 d p₀ G M j)
        - r.floor a * (commonWidth187 E pr l word W₀ w a + selectedWidth187 d p₀ G M₀ j))) / r.A =
      prediction d r p₀ pr l M h := by
  intro w
  exact factor187 d r p₀ pr l M h word W₀ Z w (selectedWidth187 d p₀ G M₀)
    hw (sums212 D m q A ord Z _ hq hl hA)
    ((fixed212 d p₀ G M₀ hm₀).trans (fixed212 d p₀ G M hm).symm)

omit [IsGalois ℚ E] in
theorem constant212 (hm : Function.Bijective M.mulVec)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec)
    (hw : ∀ a, r.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (c t : ℝ) :
    let w := widths212 D m q A ord Z (reserveDepth d p₀ G)
    linear203 (aggregate212 d r p₀ pr l M word W₀ w) c (fun _ => t) =
      c + t * shiftSlope187 r pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) := by
  intro w
  unfold linear203
  rw [← Finset.mul_expect,mean212 d r p₀ pr l M word W₀ w hm Z hw
    (sums212 D m q A ord Z _ hq hl hA)]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.widths212
#print axioms Erdos366.Skeleton.Neutral.sums212
#print axioms Erdos366.Skeleton.Neutral.prediction212
#print axioms Erdos366.Skeleton.Neutral.constant212
