import SK228Packets
import SK228Predict
import SK228Widths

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

omit [IsGalois ℚ E] in
/-- Actual row costs against actual tensor widths at either uniform
endpoint. The only cost estimate is made on each isolated packet. -/
theorem endpoint228 (hm : Function.Bijective M.mulVec)
    (hq : ∀ k i, D.Step (q k i)) (hl : ∀ k i g u, q k i g u ≤ m)
    (hA : ∀ k, Function.Bijective (A k).mulVec)
    (hw : ∀ a, p.width a = W₀ + ∑ k, if word a k ∈ Z then -reserveDepth d p₀ G else 0)
    (t ε : ℝ)
    (hpacket : ∀ a c,
      |pieceNet228 d p sys pr l t a c -
        t * chargeWidth228 d p pr l (reserveDepth d p₀ G) a c| ≤ ε) :
    |value228 (XZ d p) sys pr l M (debit228 d p id sys pr l) (fun _ => t) -
      linear203 (rowWeight228 d p p₀ pr l M word W₀ D m q A ord Z) 0 (fun _ => t)| ≤
      (Count d:ℝ) * ε := by
  rw [atConst228 d p p₀ pr l M word W₀ D m q A ord Z hm hq hl hA hw t]
  have he := priceAt228 d p id sys pr l M hm.1 t
  have h := average228 (pieceNet228 d p sys pr l t)
    (chargeWidth228 d p pr l (reserveDepth d p₀ G)) t ε
    (by rw [Fintype.card_fin]; exact p.many) hpacket
  rw [Fintype.card_fin,totalWidth228] at h
  rw [show value228 (XZ d p) sys pr l M (debit228 d p id sys pr l) (fun _ => t) =
    (∑ a, ∑ c, pieceNet228 d p sys pr l t a c) / p.A from he]
  exact h


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.endpoint228
