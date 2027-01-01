import SK353Peak
import SK352End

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


open Global366.GainLink.Packet Global366.GainLink
open Global366.SlotEnergy.Component Global366.SlotEnergy.Component.Splice.Cross
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Sink.Exchange
open Station Finset
set_option maxHeartbeats 1200000
variable {M k r j Z : ℕ} {I J : Type} {X u v : ℝ} (T : Slots E M) (g : Aut E)

abbrev Read353 (E : Type) [Field E] [NumberField E] :=
  Aut E → (E →ₐ[ℚ] ℂ) → ℝ → ℕ → ℝ

def samples353 (X : ℝ) (p : Read353 E) (q : Tests353 E M n) : ℝ :=
  p q.1 q.2.1 (freq353 T q.1 X q.2.2.1) (q.2.2.2.val+1)

omit [IsGalois ℚ E] in
theorem extend353 (hn : 0 < n) (Y : Sheet T P (dyad (2*n)))
    (p q : Read353 E)
    (hp : ∀ g τ u v b, 0 < u → 0 < v → 0 < b → stamp352 T g X u = stamp352 T g X v →
      p g τ u b = p g τ v b)
    (hq : ∀ g τ u v b, 0 < u → 0 < v → 0 < b → stamp352 T g X u = stamp352 T g X v →
      q g τ u b = q g τ v b)
    (hm : ∀ i : Tests353 E M n, samples353 T X p i ≤ samples353 T X q i)
    (τ : E →ₐ[ℚ] ℂ) (hu : 0 < u) {l : ℕ}
    (hl : l < univ.sup (fun i => Y.sourceOrders X i g u)) :
    p g τ u (l+1) ≤ q g τ u (l+1) := by
  let i : Tests353 E M n :=
    (g,τ,stamp352 T g X u,⟨l,hl.trans_le (peak353 T g Y hn X u)⟩)
  let v := freq353 T g X (stamp352 T g X u)
  have hv : 0 < v := pos353 T g X _
  have he : stamp352 T g X v = stamp352 T g X u := stamp353 T g hu X
  rw [← hp g τ v u _ hv hu (Nat.succ_pos _) he,← hq g τ v u _ hv hu (Nat.succ_pos _) he]
  exact hm i

def norm353 (Y : Sheet T P r) (f : S → Prof E) (X : ℝ) (L : P → Coord n S → E)
    (x y c d : E)
    (e : ∀ (g : Aut E) (u : ℝ), 0 < u → ∀ b, 0 < b →
      Pairing (fun i => Y.sourceOrders X i g u) (finalOrders f n g u) b) : Read353 E :=
  fun g τ u b => if h : 0 < u ∧ 0 < b then
    ‖τ (rawDet L x y c d g _ _ b (e g u h.1 b h.2))‖ else 0

omit [IsGalois ℚ E] [Fintype P] in
theorem fixed353 (Y : Sheet T P r) (A : S → Station E M) (hA : ∀ s, (A s).T = T)
    (R : S → Request E Z) (l : S → Line k) (L : P → Coord n S → E) (x y c d : E)
    (e : ∀ (g : Aut E) (u : ℝ), 0 < u → ∀ b, 0 < b →
      Pairing (fun i => Y.sourceOrders X i g u)
        (finalOrders (fun s => (A s).rows (R s) k (l s) X) n g u) b)
    (τ : E →ₐ[ℚ] ℂ) (b : ℕ) (hu : 0 < u) (hv : 0 < v) (hb : 0 < b)
    (h : stamp352 T g X u = stamp352 T g X v) :
    let p := norm353 T Y (fun s => (A s).rows (R s) k (l s) X) X L x y c d e
    p g τ u b = p g τ v b := by
  simp only [norm353,dite_eq_left (show 0 < u ∧ 0 < b from ⟨hu,hb⟩),
    dite_eq_left (show 0 < v ∧ 0 < b from ⟨hv,hb⟩)]
  exact compress352 T g h Y A hA R l L x y c d τ b _ _

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.Read353
#print axioms Erdos366.Skeleton.Neutral.samples353
#print axioms Erdos366.Skeleton.Neutral.extend353
#print axioms Erdos366.Skeleton.Neutral.norm353
#print axioms Erdos366.Skeleton.Neutral.fixed353
