import SK1530End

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


open Erdos366.RingGate Erdos366.BatchGate Erdos366.CellGate Erdos366.MomentProof
open Erdos366.CollisionGate Real Module

def supply1552 (S₀ : Finset ℕ) (p d₀ digit : ℕ) (c : L → ℝ)
    (hb : 0 < batch G) : Prop :=
  let s := Erdos366.BatchGate.Places E (insert p S₀)
  0 < p ∧ p ∉ S₀ ∧ log p ≤ 2*(log G)^3 ∧ 100 ≤ log G ∧
  ∃ (δ : 𝓞 E) (h : ∀ v ∈ s, OneStep v δ),
    (∀ σ : E →+* ℂ, ‖σ δ‖ ≤ (((∏ q ∈ insert p S₀, q^2) / 2 : ℕ) : ℝ) * Erdos366.RingGate.mass σ) ∧
    Prepared (Erdos366.RingGate.actual s hb δ h) ∧
    ∃ M : L → Matrix (Fin (batch G)) (Fin (batch G)) (𝓞 E),
      (∀ l i j (σ : E →+* ℂ), ‖σ (M l i j)‖ ≤ exp (3*(log G)^3)) ∧
      ∀ x₀ y₀ j : ℕ, j ≤ x₀ →
        let H := sourceH S₀ p d₀ x₀ y₀ j
        ∃ (U : L → Set (Fin (batch G) → 𝓞 E)) (m : L → ↥s → ℕ),
          (∀ l v, (m l v : ℝ) = c l * Erdos366.BatchGate.lengths s H p (batch G) digit v) ∧
          Erdos366.RingGate.Labels (Erdos366.RingGate.actual s hb δ h) M U m ∧
          ∀ l, LogPrices E (c l * Erdos366.BatchGate.width H p (batch G) digit) (log G) (U l)

theorem source1552 (pr : Finset Nat.Primes) (hi : Imaginary E) :
    ∃ p : ℕ → ℕ, splitSequence E pr p ∧
    ∀ᶠ G : ℕ in atTop,
      ∃ hb : 0 < batch G, supply1552 (E := E) (primes1514 pr) (p G) (denom1514 d)
        (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G) (share d) hb := by
  let _ : IsTotallyComplex E := ⟨fun v => ⟨v.embedding, hi v.embedding, v.mk_embedding⟩⟩
  have hs : Erdos366.BatchGate.PrimeSet (primes1514 pr) := by
    intro q hq
    obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq
    exact b.property
  have hc (l : L) : 0 < share d l := by
    unfold share
    positivity
  have hu (l : L) : share d l ≤ 1 := by
    unfold share
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have hm (l : L) : ∃ a : ℕ, share d l * (denom1514 d:ℝ) = a := by
    have hd : (2:ℕ)^d.depth l ∣ denom1514 d := by
      unfold denom1514
      apply Finset.dvd_lcm
      exact Finset.mem_univ _
    obtain ⟨a,ha⟩ := hd
    refine ⟨a,?_⟩
    rw [share,ha,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,inv_mul_cancel_left₀ (by positivity)]
  choose a ha using hm
  obtain ⟨p,asym,good⟩ := Erdos366.MomentProof.alphabets E (primes1514 pr) hs
    (denomPos1514 d) hc hu ha
  have he : 0 < finrank ℚ E := finrank_pos
  refine ⟨p,⟨asym,?_⟩,?_⟩
  · filter_upwards [good] with G h
    refine ⟨h.1,h.2.2.1,?_⟩
    intro b hb eq
    exact h.2.1 (Finset.mem_image.mpr ⟨b,hb,eq.symm⟩)
  filter_upwards [good,log_top.eventually (eventually_ge_atTop 100),
    log2_top.eventually (eventually_ge_atTop (-(logRoot E - log (2*π*exp 1)))),
    eventually_all.mpr (fun l => eventually_high he (denomPos1514 d) (hc l) (hu l) asym),
    asym.eventually (gt_mem_nhds (show (1:ℝ)<2 by norm_num))]
    with G h hg hD hi lim
  obtain ⟨prime,out,_,hb,δ,unit,bd,prep,M,hm,alph⟩ := h
  have lp : log (p G) ≤ 2*(log G)^3 :=
    ((div_lt_iff₀ (show 0 < (log G)^3 by positivity)).mp lim).le
  refine ⟨hb,prime.pos,out,lp,hg,δ,unit,bd,prep,M,hm,?_⟩
  intro x₀ y₀ j _ H
  obtain ⟨U,hu₀,eq⟩ := source_width hs prime.pos x₀ y₀ j (denom1514 d)
  have same : U^(denom1514 d) = H := eq
  obtain ⟨W,k,hk,lab,prc⟩ := alph U hu₀
  rw [same] at hk prc
  refine ⟨W,k,hk,lab,fun l => take_logs E hb hg hD ?_ (prc l)⟩
  apply le_trans (hi l).2.2.2.2.1
  unfold Erdos366.BatchGate.width Erdos366.LeafScale.high
  rw [mul_add]
  exact le_add_of_nonneg_of_le (mul_nonneg (hc l).le (Real.log_natCast_nonneg H)) (by apply le_of_eq; ring)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.supply1552
#print axioms Erdos366.Skeleton.Neutral.source1552
