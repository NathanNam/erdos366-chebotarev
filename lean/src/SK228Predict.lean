import SK228Average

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
  (p : Plan d G) (sys : WindowPrice.System E) (p₀ : ℕ → ℕ)
  (pr : Finset Nat.Primes) (l : ℕ) (M : Rows d) (word : Fin p.A ≃ (K → I)) (W₀ : ℝ)
  (D : Mesh) (m : ℕ) (q : K → I → Profile J)
  (A : K → Matrix (Fin (Fintype.card I)) I (𝓞 E))
  (ord : K → I ≃ Fin (Fintype.card I)) (Z : Finset I)

/-- Weight for the product index under averaging over *both* indices. -/
def rowWeight228 (z : Fin p.A × Fin (Count d)) : ℝ :=
  let w := widths212 D m q A ord Z (reserveDepth d p₀ G)
  (Count d:ℝ) * (commonWidth187 E pr l word W₀ w z.1 + selectedWidth187 d p₀ G M z.2)

omit [IsGalois ℚ E] in
theorem atConst228 (hm : Function.Bijective M.mulVec)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec)
    (hw : ∀ a, p.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (t : ℝ) :
    linear203 (rowWeight228 d p p₀ pr l M word W₀ D m q A ord Z) 0 (fun _ => t) =
      t * shiftSlope187 (XZ d p) pr l (Fintype.card (Current d)) (reserveDepth d p₀ G) := by
  let w := widths212 D m q A ord Z (reserveDepth d p₀ G)
  have he := product228 (fun a j =>
    commonWidth187 E pr l word W₀ w a + selectedWidth187 d p₀ G M j) t
  rw [Fintype.card_fin] at he
  refine he.trans ?_
  exact (
    constant212 d (XZ d p) p₀ pr l M word W₀ D m q A ord Z hm hq hl hA hw 0 t).trans (zero_add _)


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.rowWeight228
#print axioms Erdos366.Skeleton.Neutral.atConst228
