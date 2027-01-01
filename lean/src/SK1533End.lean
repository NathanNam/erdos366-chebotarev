import SK1533Volume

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


open Erdos366.RingGate Erdos366.BatchGate Erdos366.AgreeGate Erdos366.MomentProof
open scoped NumberField
open Module Global366.GainLink.Packet
omit [IsGalois ℚ E]

theorem reserveWord1533 (p₀ : ℕ → ℕ) {cap W : ℝ} (r : List (Move1493 d G cap))
    (q : Array1497 d p₀ r W) (l : Fin q.p.A) (j : Fin G) (c : Alphabet d) :
    W - ((reserveIndex1513 d (put1509 j.val (q.word l) c)).val : ℝ) * reserveDepth d p₀ G =
      Sum.elim (fun _ => q.p.width l)
        (Sum.elim (fun _ => q.p.width l) (fun _ => q.p.width l - reserveDepth d p₀ G)) c := by
  rw [totalWidth1513]
  rcases c with c | c | c
  · have h : Sum.inl c ∉ zone1497 d := by
      intro hh
      rw [zone1497, Finset.mem_map] at hh
      obtain ⟨w, _, hw⟩ := hh
      change (Sum.inr (Sum.inr w) : Alphabet d) = Sum.inl c at hw
      cases hw
    rw [ite_eq_right h,add_zero]
    rfl
  · have h : Sum.inr (Sum.inl c) ∉ zone1497 d := by
      intro hh
      rw [zone1497, Finset.mem_map] at hh
      obtain ⟨w, _, hw⟩ := hh
      change (Sum.inr (Sum.inr w) : Alphabet d) = Sum.inr (Sum.inl c) at hw
      cases Sum.inr.inj hw
    rw [ite_eq_right h,add_zero]
    rfl
  · have h : Sum.inr (Sum.inr c) ∈ zone1497 d := by
      rw [zone1497, Finset.mem_map]
      exact ⟨c, Finset.mem_univ _, rfl⟩
    rw [ite_eq_left h,← sub_eq_add_neg]
    rfl

theorem wordSize1533 (pr : Finset Nat.Primes) (p₀ : ℕ → ℕ)
    (hp : (p₀ G).Prime) (out : p₀ G ∉ primes1514 pr) (split : Erdos366.BatchGate.Split E (p₀ G))
    (hx : G ≤ Erdos366.WidthRange.x (denom1514 d) (p₀ G) G)
    (hb : 0 < batch G) (δ : 𝓞 E) (hδ : ∀ v ∈ Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr)), OneStep v δ)
    {cap : ℝ} (r : List (Move1493 d G cap)) (q : Array1497 d p₀ r (baseWidth1514 d pr p₀ G))
    (l : Fin q.p.A) (j : Fin G) (c : Alphabet d) :
    let s := Erdos366.BatchGate.Places E (insert (p₀ G) (primes1514 pr))
    let d₀ := denom1514 d
    let x₀ := Erdos366.WidthRange.x d₀ (p₀ G) G
    let y₀ := Erdos366.WidthRange.y d₀ G
    let digits := Erdos366.LeafScale.digits (finrank ℚ E) d₀ G
    let i := (reserveIndex1513 d (put1509 j.val (q.word l) c)).val
    let H := sourceH (primes1514 pr) (p₀ G) d₀ x₀ y₀ i
    Real.log (Nat.card (Batch (localData (actual s hb δ hδ)) (Erdos366.BatchGate.lengths s H (p₀ G) (batch G) digits))) =
      (batch G:ℝ) * finrank ℚ E *
        (Sum.elim (fun _ => q.p.width l)
          (Sum.elim (fun _ => q.p.width l) (fun _ => q.p.width l - reserveDepth d p₀ G)) c) := by
  intro s d₀ x₀ y₀ digits i H
  have hs : PrimeSet (primes1514 pr) := by
    intro a ha
    obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp ha
    exact z.property
  have hi : i ≤ G := Nat.le_of_lt_succ (reserveIndex1513 d (put1509 j.val (q.word l) c)).isLt
  refine (sourceSize1533 hs hp out split hb δ hδ d₀ x₀ y₀ i digits).trans ?_
  apply congrArg ((batch G:ℝ) * finrank ℚ E * ·)
  rw [← reserveWord1533 d p₀ r q l j c]
  change Erdos366.WidthRange.reserved (primes1514 pr) (finrank ℚ E) d₀ (p₀ G) G i =
    baseWidth1514 d pr p₀ G - (i:ℝ) * reserveDepth d p₀ G
  unfold baseWidth1514
  rw [Erdos366.WidthRange.expansion hs hp.pos (hi.trans hx),
    Erdos366.WidthRange.expansion hs hp.pos (Nat.zero_le _),Nat.cast_zero,zero_mul,sub_zero]
  rfl

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.reserveWord1533
#print axioms Erdos366.Skeleton.Neutral.wordSize1533
