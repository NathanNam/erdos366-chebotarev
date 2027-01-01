import SK276Family
import SK276Thick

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


open OAI.NumberTheory.Beal.NeutralSubstitution Real
/-- The common prime does not require simultaneous recurrence intervals. -/
theorem common276 {ι : Type} [Fintype ι] (e : ℕ) (he : 0 < e)
    {δ : ℝ} (hd : 0 < δ) (good : ι → ℕ → Prop)
    (hg : ∀ i, ∃ gap : ℕ, ∀ B T : ℕ, ∃ t ≥ B, ∀ j ∈ Set.Icc t (t+T),
      ∃ k ∈ Set.Icc j (j+gap), good i k) :
    ∃ C > (0 : ℝ), ∀ R : ℝ, ∃ p : Nat.Primes, R ≤ log p.val ∧
      ∃ m : ℕ, (m:ℝ) ≤ C * log p.val ∧
        ∀ B : ℝ, ∃ k : ι → Fin m → ℕ,
        (∀ i j, good i (k i j) ∧ B ≤ δ*k i j) ∧
        ∀ i, CoversOrbit184 p e (fun j => logBand hd (δ*k i j)) := by
  choose gap hgap using hg
  choose N f hf using fun i => thick276 hd (hgap i)
  have he' : 0 < (e:ℝ) := Nat.cast_pos.mpr he
  let A := fun (i : ι) (t : ℝ) => ∃ k, good i k ∧ δ*k ≤ e*t ∧ e*t + δ/2 ≤ δ*(k+1:ℝ)
  have h (i : ι) : ∀ B T : ℝ, ∃ t ≥ B, ∀ x ∈ Set.Icc 0 T,
      ∃ j : Fin (N i), A i (t+x+f i j / e) := by
    intro B T
    obtain ⟨a,ha,h⟩ := hf i (e*B) (e*T)
    refine ⟨a/e,(le_div_iff₀' he').mpr ha,?_⟩
    intro x hx
    obtain ⟨j,k,hk,hl,hu⟩ := h (e*x)
      ⟨mul_nonneg he'.le hx.1,mul_le_mul_of_nonneg_left hx.2 he'.le⟩
    refine ⟨j,k,hk,?_⟩
    rw [mul_add,mul_add,mul_div_cancel₀ _ he'.ne',mul_div_cancel₀ _ he'.ne']
    exact ⟨hl,hu⟩
  obtain ⟨C,hC,hp⟩ := family276 ordinary184 (N := N) (fun i j => f i j / e)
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
#print axioms Erdos366.Skeleton.Neutral.common276
