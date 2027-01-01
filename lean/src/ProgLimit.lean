import ProgBase

namespace Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open GainLink.Packet Finset Filter MeasureTheory Spectral93 BandArch Corr
open scoped Classical Topology
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

variable {M : ℕ} [NeZero M]

/-- Any formula depending only on the cutoff and the two pulses can be tested
by an ordinary real limit, without quantification over auxiliary meshes. -/
theorem two_limit_iff (hl : 2 < M) (f : Pulse M → Pulse M → ℝ → ℝ)
    (he : ∀ (d e : Pulse M) (D : Mesh), D.z 0 = 1 → 192 ≤ D.z D.N →
      TableStep M D (pulseTable d (D.z D.N)) → TableStep M D (pulseTable e (D.z D.N)) →
      primePart M D (pulseTable d (D.z D.N)) (pulseTable e (D.z D.N)) = f d e (D.z D.N)) :
    OnTwo M (ContactTransfer (M:=M)) ↔
      ∀ d e : Pulse M, Tendsto (f d e) atTop
        (𝓝 (∑ χ : DirichletCharacter ℂ M, primeValue χ (fullPulse d) (fullPulse e))) := by
  have eq (d e : Pulse M) (D : Mesh) (v : ℝ) (h0 : D.z 0 = 1) (h1 : D.z D.N = v)
      (hv : 192 ≤ v) (hd : TableStep M D (pulseTable d v))
      (he' : TableStep M D (pulseTable e v)) :
      primePart M D (pulseTable d v) (pulseTable e v) = f d e v := by
    subst v
    exact he d e D h0 hv hd he'
  constructor
  · intro h d e
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    let X := fun n => max 192 (x n)
    have hX : Tendsto X atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) hx
    have hL (n : ℕ) : 192 ≤ X n := le_max_left _ _
    obtain ⟨D,h0,h1,hd,he',_,_⟩ := two_pulse_sequence hl d e X hL
    have hp := h X D hX hL h0 h1 d hd e he'
    unfold ContactTransfer at hp
    apply hp.congr'
    filter_upwards [hx.eventually (eventually_ge_atTop 192)] with n hn
    exact (eq d e (D n) (X n) (h0 n) (h1 n) (hL n) (hd n) (he' n)).trans
      (congrArg (f d e) (max_eq_right hn))
  · intro h X D hX hL h0 h1 d hd e he'
    exact ((h d e).comp hX).congr' (Eventually.of_forall fun n =>
      (eq d e (D n) (X n) (h0 n) (h1 n) (hL n) (hd n) (he' n)).symm)

/-- The corresponding equivalence for a fixed binary grid test retains
the grid condition, with no regularity assumption on the cutoff formula. -/
theorem fixed_limit_iff (hl : 2 < M) (f : Pulse M → (ℕ → ℝ → Prop) → ℝ → ℝ)
    (he : ∀ (d : Pulse M) (s : ℕ → ℝ → Prop) (D : Mesh), D.z 0 = 1 → 192 ≤ D.z D.N →
      TableStep M D (pulseTable d (D.z D.N)) → TableStep M grid (tableBit s) →
      TableStep M D (tableBit s) →
      primePart M D (pulseTable d (D.z D.N)) (tableBit s) = f d s (D.z D.N)) :
    OnTest M (ContactTransfer (M:=M)) ↔
      ∀ (d : Pulse M) (s : ℕ → ℝ → Prop), TableStep M grid (tableBit s) →
        Tendsto (f d s) atTop
          (𝓝 (∑ χ : DirichletCharacter ℂ M, primeValue χ (fullPulse d) (tableBit s))) := by
  have eq (d : Pulse M) (s : ℕ → ℝ → Prop) (D : Mesh) (v : ℝ)
      (h0 : D.z 0 = 1) (h1 : D.z D.N = v) (hv : 192 ≤ v)
      (hd : TableStep M D (pulseTable d v)) (hg : TableStep M grid (tableBit s))
      (hs : TableStep M D (tableBit s)) :
      primePart M D (pulseTable d v) (tableBit s) = f d s v := by
    subst v
    exact he d s D h0 hv hd hg hs
  constructor
  · intro h d s hg
    rw [tendsto_iff_seq_tendsto]
    intro x hx
    let X := fun n => max 192 (x n)
    have hX : Tendsto X atTop atTop := tendsto_atTop_mono (fun n => le_max_right _ _) hx
    have hL (n : ℕ) : 192 ≤ X n := le_max_left _ _
    obtain ⟨D,h0,h1,hd,_,_,hs⟩ := two_pulse_sequence hl d d X hL
    have hp := h X D hX hL h0 h1 d hd s hg (hs _ hg)
    unfold ContactTransfer at hp
    apply hp.congr'
    filter_upwards [hx.eventually (eventually_ge_atTop 192)] with n hn
    exact (eq d s (D n) (X n) (h0 n) (h1 n) (hL n) (hd n) hg (hs _ hg n)).trans
      (congrArg (f d s) (max_eq_right hn))
  · intro h X D hX hL h0 h1 d hd s hg hs
    exact ((h d s hg).comp hX).congr' (Eventually.of_forall fun n =>
      (eq d s (D n) (X n) (h0 n) (h1 n) (hL n) (hd n) hg (hs n)).symm)

end
end Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
open Global366.SlotEnergy.Component.Splice.Cross.Tail.Reflection.Progression
#print axioms two_limit_iff
#print axioms fixed_limit_iff
