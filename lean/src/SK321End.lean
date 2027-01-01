import SK321Slice
import SK317End
import SK320End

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


open Erdos366.Skeleton.ShortRows OAI.NumberTheory.Transcendence.Arith.Gauge
open Global366.SlotEnergy.Component.Splice.Cross.Tail
open Global366.GainLink.Packet
variable {M : ℕ} (R : Slots E M) (D : Mesh) (i : S) (σ : Gal(E/ℚ))

omit [IsGalois ℚ E] in
theorem pole321 (w : ℕ → ℕ → ℕ)
    (hw : ∀ g : Gal(E/ℚ), port249 d D i σ g = w (R.label g))
    {s ρ : ℝ} (hs : 0 < s) (hr : 1 < ρ)
    (hp : ∀ v : FinPlace E, (∃ m, resonant D s ρ v.resPrime m) →
      v.resPrime.val ≡ R.label (frob v) [MOD M]) :
    poleSum183 d D i σ s ρ ≤
      ∑ r ∈ Finset.Ico 1 M, ∑ m ∈ Finset.range D.N, (w r m : ℝ) *
        ∑ p ∈ band315 D s ρ M r m, Real.log p.val := by
  let f := fun r => scalarCost183 (fun v : FinPlace E => quota317 D (w r) s ρ M r v.resPrime)
  refine (poleMean183 d D i σ s ρ).le
    (hasMean_sum (f:=f) (fun r _ => mean317 E D (w r) M r hs hr)) ?_
  rintro (v|v)
  · simp [f,scalarCost183]
  have h0 (r : ℕ) : 0 ≤ f r (.fin v) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hmem : R.label (frob v) ∈ Finset.Ico 1 M :=
    Finset.mem_Ico.mpr ⟨R.pos _,R.lt _⟩
  apply le_trans _ (Finset.single_le_sum (fun r _ => h0 r) hmem)
  rw [← portQuota249 d D i σ,scalarCost183,quota249,hw]
  dsimp only [f]
  rw [scalarCost183,quota317]
  by_cases hv : ∃ m, resonant D s ρ v.resPrime m
  · rw [ite_eq_left (hp v hv)]
  · simp [constOff200 D _ hv]

theorem upper321 (hD : partition d D) (hl : LabelProfile R (d.scalar i))
    {ρ ε : ℝ} (hr : 1 < ρ) (he : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, poleSum183 d D i σ (ρ^j) ρ ≤
      ρ^j * (delta d (some i)+ε) := by
  obtain ⟨w,hw⟩ := slices321 d R D i σ hl
  let U := Finset.Ico 1 M
  let η := ε/((U.card:ℝ)+1)
  have hu : 0 < (U.card:ℝ)+1 := by positivity
  have hη : 0 < η := div_pos he hu
  have ht : (U.card:ℝ) * η ≤ ε :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right one_pos.le) hη.le).trans_eq
      (mul_div_cancel₀ ε hu.ne')
  let : NeZero M := ⟨R.prime.ne_zero⟩
  have hs : ∀ᶠ j : ℕ in atTop, ∀ r ∈ U,
      (∑ m ∈ Finset.range D.N, (w r m : ℝ) *
        ∑ p ∈ band315 D (ρ^j) ρ M r m, Real.log p.val) ≤
      ρ^j * ((Nat.totient M : ℝ)⁻¹ * grid321 D (w r) + η) := by
    refine (eventually_all_finset _).mpr fun r h => bound317 D (w r) ?_ hr hη
    exact Nat.Coprime.symm (R.prime.coprime_iff_not_dvd.mpr fun h' =>
      (Finset.mem_Ico.mp h).2.not_ge (Nat.le_of_dvd (Finset.mem_Ico.mp h).1 h'))
  filter_upwards [hs,band316 D hr R.prime.pos R.orderM] with j hj hp
  have hp' (v : FinPlace E) (hv : ∃ m, resonant D (ρ^j) ρ v.resPrime m) :
      v.resPrime.val ≡ R.label (frob v) [MOD M] := hp v hv _ (R.lt _) (R.act _)
  have hpos := pow_pos (zero_lt_one.trans hr) j
  refine (pole321 d R D i σ w hw hpos hr hp').trans ((Finset.sum_le_sum hj).trans ?_)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
    ← target321 d R D i σ hD w hw]
  exact mul_le_mul_of_nonneg_left (add_le_add le_rfl ht) hpos.le

theorem labels321 (T : Family E) (hD : partition d D) (hl : LabelProfile R (d.scalar i))
    {η : ℝ} (hη : 0 < η) :
    ∃ a : ℝ, 0 < a ∧ ∀ δ ∈ Set.Ioo 0 a, ∀ᶠ j : ℕ in atTop, ∀ σ : Gal(E/ℚ),
      atBand d T D (some i) σ η (Real.exp δ) j :=
  pool320 d T D i hD (fun _ hr _ he => eventually_all.mpr fun σ =>
    upper321 d R D i σ hD hl hr he) hη

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.pole321
#print axioms Erdos366.Skeleton.Neutral.upper321
#print axioms Erdos366.Skeleton.Neutral.labels321
