import SK1513Raw
import SK1513Width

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


open Erdos366.RawPacket
open Erdos366.MomentProof Erdos366.RingGate Erdos366.QuotientTerm
open Erdos366.RunFactors Erdos366.CascadeGate Erdos366.TwoCuts Erdos366.BaseChange
open Global366.GainLink.Packet
open scoped NumberField
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000

variable (S₀ : Finset ℕ) (p₀ : ℕ → ℕ) (d₀ digits x₀ y₀ : ℕ)
  (hb : 0 < batch G) (tag : L → Sector) (I : Sector) (tree : Tree L Unit) (V W : ℝ)

def available1513 : Prop :=
  let s := Erdos366.BatchGate.Places E (insert (p₀ G) S₀)
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    Prepared (Erdos366.RingGate.actual s hb δ h) ∧
    ∃ (M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E))
      (a : Fin (G+1) → Cell1504 G δ tag I tree),
      let start := fun word => a (reserveIndex1513 d word)
      (∀ word, Sized V (toFrame1505 (start word))) ∧
      ∀ {cap : ℝ} (t : List (Move1493 d G cap)) (q : Array1497 d p₀ t W)
        (l : Fin q.p.A) (j : Fin G) (c : Alphabet d),
        let word := put1509 j.val (q.word l) c
        let i := (reserveIndex1513 d word).val
        let z := q.p.width l + (if c ∈ zone1497 d then -reserveDepth d p₀ G else 0)
        (start word).leaf.M = M ∧
        ∃ n : L → ↥s → ℕ,
          (∀ b v, (n b v : ℝ) = share d b * Erdos366.BatchGate.lengths s
            (sourceH S₀ (p₀ G) d₀ x₀ y₀ i) (p₀ G) (batch G) digits v) ∧
          Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ h) M (start word).leaf.L n ∧
          ∀ b, LogPrices E (share d b * z) (Real.log G) ((start word).leaf.L b)

omit [IsGalois ℚ E] in
theorem wordStarts1513
    (H : Erdos366.UniformStep.Ready E G S₀ (share d) d₀ (p₀ G) digits hb)
    (ht : Ordered I tree) (lab : labels tag tree) (hx : G ≤ x₀)
    (hw : ∀ j ≤ G, Erdos366.BatchGate.width
      (sourceH S₀ (p₀ G) d₀ x₀ y₀ j) (p₀ G) (batch G) digits =
        W - (j:ℝ) * reserveDepth d p₀ G)
    (hd : 0 ≤ reserveDepth d p₀ G) (hw₀ : 0 ≤ W)
    (hV : W + 3*(Real.log G)^3 ≤ V) :
    available1513 d S₀ p₀ d₀ digits x₀ y₀ hb tag I tree V W := by
  have H' : ∀ j ≤ G, ∀ l, share d l * Erdos366.BatchGate.width
      (sourceH S₀ (p₀ G) d₀ x₀ y₀ j) (p₀ G) (batch G) digits + 3*(Real.log G)^3 ≤ V := by
    intro j hj l
    rw [hw j hj]
    refine le_trans (add_le_add_left ?_ _) hV
    have lo := posShare1502 d l
    have hi : share d l ≤ 1 := by
      unfold share
      exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
    calc
      _ ≤ share d l * W := mul_le_mul_of_nonneg_left
        (sub_le_self _ (mul_nonneg (by positivity) hd)) lo.le
      _ ≤ W := mul_le_of_le_one_left hw₀ hi
  obtain ⟨δ,h,hp,M,a,ha⟩ := raw1513 S₀ (share d) d₀ (p₀ G) digits x₀ y₀ hb H
    tag I tree ht lab V hx H'
  refine ⟨δ,h,hp,M,a,fun word => (ha (reserveIndex1513 d word)).1,?_⟩
  intro cap t q l j c word i z
  have hi : i ≤ G := Nat.le_of_lt_succ (reserveIndex1513 d word).isLt
  have eq : Erdos366.BatchGate.width (sourceH S₀ (p₀ G) d₀ x₀ y₀ i) (p₀ G) (batch G) digits = z :=
    (hw i hi).trans (totalWidth1513 d p₀ t q l j c)
  obtain ⟨_,hM,n,hn,lab',logs⟩ := ha (reserveIndex1513 d word)
  refine ⟨hM,n,hn,lab',?_⟩
  rw [← eq]
  exact logs

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.available1513
#print axioms Erdos366.Skeleton.Neutral.wordStarts1513
