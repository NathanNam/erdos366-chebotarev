import SK656End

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


open Matrix Erdos366.Change Erdos366.Hermite
open scoped Matrix.Norms.L2Operator
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "H" => Matrix ι ι ℂ

set_option maxHeartbeats 4300000
set_option maxRecDepth 15000

open Finset
open scoped BigOperators
variable {N : ℕ} {ω : ℂ}

open Erdos366.Change Erdos366.Noise Erdos366.Chain
variable {K : Type} {bs : List (Erdos366.Chain.Link K ι)} {e : ι → K}

variable [Fintype K] {ρ : K → ℝ} {z : K → ℂ}

open Erdos366.Head
variable {A : Type} {r : ℝ}

variable [Fintype A] [Nonempty A]

theorem total657 (ρ : K → ℝ) (l : List (SignalNode K A ι)) (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) :
    (𝔼 s : A, (((tail p)ᴴ * tail p).trace +
      Erdos366.Noise.totalCost (family ρ l s)).re) =
      (∑ i, p i) + 2 * (l.map nodeB).sum := by
  have ht : ((tail p)ᴴ * tail p).trace = ∑ i, (p i : ℂ) := tail_diagonal p hp
  simp only [Complex.add_re,ht,← Complex.ofReal_sum,Complex.ofReal_re]
  rw [expect_add_distrib,Fintype.expect_const,← sum_B ρ l,
    Fintype.expect_eq_sum_div_card,div_eq_inv_mul,Bsum,rmean]
  ring

variable [DecidableEq K]
variable (x : A → ℕ → ι → ℂ) (μ : ℕ → ι → ℂ)
  (key : ℕ → ι → K) (hk : ∀ j, Function.Injective (key j))

theorem batch657 (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (b : ι → K) (hi : Function.Injective b)
    (hb : Function.Bijective (Erdos366.Affine.label bs e)) (hz : z ∈ torus ρ)
    (u : A → K → ℂ) (hu : ∀ s j, ‖u s j‖ = 1)
    (hw : IsPrimitiveRoot ω N) (hr₀ : 0 ≤ r) (hr : r < 1)
    (hc : ∀ b ∈ bs, ‖central b‖ ≤ r) (k : ℕ) (hk₀ : 0 < k) (hn : 2*k+2 < N) :
    (𝔼 s : A, observe656 (ρ:=ρ) x μ key (tail p) b hb z (u s) ω N s) ≤
      (1+loss642 r k)^bs.length *
        ((∑ i, p i) + 2 * ((signals x μ key hk bs).map nodeB).sum) := by
  rw [← total657 ρ _ p hp,mul_expect]
  exact expect_le_expect fun s _ => test656 x μ key hk (tail p) b hi hb hz
    (u s) (hu s) s hw hr₀ hr hc k hk₀ hn

theorem finite657 (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (b : ι → K) (hi : Function.Injective b)
    (hb : Function.Bijective (Erdos366.Affine.label bs e)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ (ω : ℂ), IsPrimitiveRoot ω N →
      ∀ (ρ : K → ℝ) (z : K → ℂ), z ∈ torus ρ →
      ∀ u : A → K → ℂ, (∀ s j, ‖u s j‖ = 1) →
      (𝔼 s : A, observe656 (ρ:=ρ) x μ key (tail p) b hb z (u s) ω N s) <
        ((∑ i, p i) + 2 * ((signals x μ key hk bs).map nodeB).sum) + ε := by
  obtain ⟨r,hr₀,hr,hc⟩ := common656 bs
  let B := (∑ i, p i) + 2 * ((signals x μ key hk bs).map nodeB).sum
  have ht : Tendsto (fun k => (1+loss642 r k)^bs.length * B) atTop (𝓝 B) := by
    simpa only [add_zero,one_pow,one_mul] using
      ((((limit642 hr₀ hr).const_add (1:ℝ)).pow bs.length).mul_const B)
  obtain ⟨k,hk₀,hk₁⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (ht.eventually (gt_mem_nhds (lt_add_of_pos_right B he)))).exists
  filter_upwards [eventually_gt_atTop (2*k+2)] with N hN
  intro ω hw ρ z hz u hu
  exact (batch657 x μ key hk p hp b hi hb hz u hu hw hr₀ hr hc k hk₀ hN).trans_lt hk₁


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.total657
#print axioms Erdos366.Skeleton.Neutral.batch657
#print axioms Erdos366.Skeleton.Neutral.finite657
