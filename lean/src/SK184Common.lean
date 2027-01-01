import SK184Dilate
import SK184Supply
import SK177Thicken

/- Adapted from OAI/NumberTheory/Beal/NeutralSubstitution/Periods.lean.
The selector is restricted to admissible primes. Distinct conjugates
can use unrelated sets of bands with their own bounded gaps. -/
namespace Erdos366.Skeleton.Neutral
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.NeutralSubstitution
open Real Filter
open scoped Topology Classical
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2100000
/-- Pass from the selected half-width bands to full good bands. -/
theorem enlarge184 {p : Nat.Primes} {e : ℕ} {δ : ℝ} (hd : 0 < δ)
    {m : ℕ} (x : Fin m → ℝ) (k : Fin m → ℕ)
    (hl : ∀ i, δ * k i ≤ x i)
    (hu : ∀ i, x i + δ/2 ≤ δ * (k i + 1 : ℝ))
    (h : CoversOrbit184 p e (fun i => logBand (half_pos hd) (x i))) :
    CoversOrbit184 p e (fun i => logBand hd (δ*k i)) := by
  intro u h₀
  obtain ⟨i,n,hi⟩ := h u h₀
  refine ⟨i,n,?_⟩
  rw [Band.mem_iff,logBand_lo,logBand_hi,← exp_add] at hi ⊢
  exact ⟨(exp_le_exp.mpr (hl i)).trans hi.1,
    hi.2.trans_le (exp_le_exp.mpr (by linarith only [hu i]))⟩

/-- One arbitrarily large rational prime and one bound on cardinality
for the entire family. Every index may use a different set of bands.
Lifts are allowed only by powers divisible by e. -/
theorem common184 {ι : Type} [Fintype ι] (e : ℕ) (he : 0 < e)
    {δ : ℝ} (hd : 0 < δ) (good : ι → ℕ → Prop)
    (hg : ∀ i, ∃ gap : ℕ, ∀ᶠ j : ℕ in atTop,
      ∃ k ∈ Set.Icc j (j+gap), good i k) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ k : ι → Fin m → ℕ,
        (∀ i j, good i (k i j) ∧ B ≤ δ*k i j) ∧
        ∀ i, CoversOrbit184 p e (fun j => logBand hd (δ*k i j)) := by
  choose gap hgap using hg
  choose N f hf using fun i => thick177 hd (hgap i)
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  let A := fun (i : ι) (t : ℝ) => ∃ k, good i k ∧ δ*k ≤ e*t ∧ e*t + δ/2 ≤ δ*(k+1:ℝ)
  have h (i : ι) : ∀ᶠ t : ℝ in atTop, ∃ j : Fin (N i), A i (t + f i j / e) := by
    filter_upwards [(tendsto_id.const_mul_atTop he').eventually (hf i)] with t ht
    obtain ⟨j,k,hk,hl,hu⟩ := ht
    refine ⟨j,k,hk,?_⟩
    rw [mul_add,mul_div_cancel₀ _ he'.ne']
    exact ⟨hl,hu⟩
  obtain ⟨C,hC,hp⟩ := family184 ordinary184 (N := N) (fun i j => f i j / e)
    (div_pos (half_pos hd) he') A h
  refine ⟨C,hC,fun R => ?_⟩
  obtain ⟨p,_,hr,m,hm,hb⟩ := hp R
  refine ⟨p,hr,m,hm,fun B => ?_⟩
  choose t ht hc using fun i => hb i ((B+δ)/e)
  choose k hk hl hu using fun i j => (ht i j).2
  refine ⟨k,fun i j => ⟨hk i j,?_⟩, fun i => enlarge184 hd
    (fun j => e * t i j) (k i) (hl i) (hu i) (dilate184 he (half_pos hd) (hc i))⟩
  have h₁ := (div_le_iff₀ he').mp (ht i j).1
  linarith only [h₁,hu i j,hd]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.enlarge184
#print axioms Erdos366.Skeleton.Neutral.common184
