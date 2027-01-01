import CY11Raw
import SK1502End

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


open Module

def denom1514 : ℕ := Finset.univ.lcm fun l => (2:ℕ)^d.depth l

def primes1514 (pr : Finset Nat.Primes) : Finset ℕ := pr.image (fun q => q.val)

omit [IsGalois ℚ E] in
theorem denomPos1514 : 0 < denom1514 d := by
  apply Nat.pos_of_ne_zero
  exact Finset.lcm_ne_zero_iff.mpr fun _ _ => pow_ne_zero _ (by decide)

theorem source1514 (pr : Finset Nat.Primes) (hi : Imaginary E) :
    ∃ p : ℕ → ℕ, splitSequence E pr p ∧
    Tendsto (fun G => (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G:ℝ) / batch G)
      atTop (𝓝 (1 / (4*(finrank ℚ E:ℝ)))) ∧
    ∀ A : ℝ, ∀ᶠ G in atTop, (p G).Prime ∧ p G ∉ primes1514 pr ∧ Erdos366.BatchGate.Split E (p G) ∧
      3*Erdos366.MomentProof.bump (Real.log G) ≤ (G:ℝ)^(-A) ∧
      ∃ hb : 0 < batch G, Erdos366.UniformStep.Ready E G (primes1514 pr) (share d) (denom1514 d)
        (p G) (Erdos366.LeafScale.digits (finrank ℚ E) (denom1514 d) G) hb := by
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
  obtain ⟨p,hp,hd,h⟩ := Erdos366.UniformStep.fresh_source E (primes1514 pr) hs
    (denomPos1514 d) hc hu ha
  refine ⟨p,⟨hp,?_⟩,hd,h⟩
  filter_upwards [h 0] with G hg
  refine ⟨hg.1,hg.2.2.1,?_⟩
  intro b hb he
  exact hg.2.1 (Finset.mem_image.mpr ⟨b,hb,he.symm⟩)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.denom1514
#print axioms Erdos366.Skeleton.Neutral.primes1514
#print axioms Erdos366.Skeleton.Neutral.denomPos1514
#print axioms Erdos366.Skeleton.Neutral.source1514
