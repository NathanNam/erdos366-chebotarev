import B57Source

namespace Erdos366.Score
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Matrix Erdos366.Change Erdos366.Noise Erdos366.Hermite Filter
open scoped Matrix.Norms.L2Operator

variable {ι n S : Type} [Fintype ι] [Fintype n] [DecidableEq n]
variable (ρ : ι → ℝ) (l : List (SignalNode ι S n)) (e k : n → ι) (p : n → ℝ)
variable [Fintype S] [DecidableEq ι]

/-- The continuous bound of Spectral 4506–4511, independent of D. -/
def ceiling (η : ℝ) (b : ℕ) (s : S) (x : ι → ℂ) (t : (ι → ℂ) × ℂ) : ℝ :=
  (b : ℝ) * ((ideal ρ l e k p s x t.1 - (H ρ l e k p t.1).re)/2 + 2*η/3)

theorem ceiling_cont (η : ℝ) (b : ℕ) (s : S) (x : ι → ℂ) (M : ℝ) :
    ContinuousOn (ceiling ρ l e k p η b s x) (region ρ M) := by
  have ht : Set.MapsTo Prod.fst (region ρ M) (torus ρ) := fun _ h => h.1
  have hc := (ideal_continuous ρ l e k p s x).comp continuous_fst.continuousOn ht
  have hh : AnalyticOnNhd ℂ (H ρ l e k p) (disk ρ) :=
    correction_analytic (tail p) k (family ρ l) (rotateRow ρ e) (disk ρ)
      (family_disk ρ l) (fun _ hz => row_disk ρ e hz)
  have hr := Complex.continuous_re.comp_continuousOn
    ((hh.continuousOn.mono (torus_subset ρ)).comp continuous_fst.continuousOn ht)
  exact continuousOn_const.mul (((hc.sub hr).div_const 2).add continuousOn_const)

variable [Nonempty S]

theorem rmean_ceiling (f : S → ℝ) (b h η : ℝ) :
    rmean (fun i => b * ((f i - h)/2 + 2*η/3)) =
      b * ((rmean f - h)/2 + 2*η/3) := by
  have he (r : ℝ) : (r - h)/2 + 2*η/3 = r/2 + (-h/2) + 2*(η/3) := by ring
  simp only [he,rmean_major]

theorem ceiling_average {α : Type} [Fintype α] [Nonempty α]
    (η : ℝ) (b : ℕ) (v : α → ℂ) (t : (ι → ℂ) × ℂ) :
    rmean (fun s => rmean fun a : ι → α => ceiling ρ l e k p η b s (v ∘ a) t) =
      b * ((observation ρ l e k p v t.1 - (H ρ l e k p t.1).re)/2 + 2*η/3) := by
  have : Nonempty (ι → α) := ⟨fun _ => Classical.choice ‹Nonempty α›⟩
  simp only [ceiling,rmean_ceiling]
  rfl

/-- Spectral 4512–4514. The bound on b is independent of the phases,
the remaining deformation parameter, and the choice of finite alphabet. -/
theorem ceiling_mean (hk : Function.Injective k) (hp : ∀ i, 0 ≤ p i)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ b : ℕ in atTop, ∀ z ∈ torus ρ, ∀ D : ℂ,
      ∀ {J : Type} [Fintype J] [DecidableEq J] [Nonempty J] (pr : J → Nat.Primes)
        {F : Type} [Field F] (κ : F →+* ℂ) (u : J → F),
        (∀ i, IsPrimitiveRoot (u i) (gridSize b (pr i) - 1)) →
        let v := alphabet (gridSize b ∘ pr) (fun i => κ (u i))
        rmean (fun s => rmean fun a => ceiling ρ l e k p η b s (v ∘ a) (z,D))
          ≤ b * ((∑ i, p i)/2 + (l.map nodeB).sum + η) := by
  have he : 0 < 2*η/3 := by positivity
  filter_upwards [source_uniform ρ l e k p hk hp he] with b hb
  intro z hz D J _ _ _ pr F _ κ u hu v
  have h := (abs_lt.mp (hb z hz pr κ u hu)).2
  rw [ceiling_average]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  dsimp only [v]
  linarith only [h]

end
end Erdos366.Score
