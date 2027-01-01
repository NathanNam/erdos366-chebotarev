import SK1076End
import A57Spacing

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


open Erdos366.Chain Erdos366.Edge
variable {I D : Type} [Fintype D] [DecidableEq D] {N : ℕ}

/-- Spectral 4864–4869 via 4475–4480. On the actual relabeled phases,
the threshold is uniform in b and needs only an upper bound for the
initial time. This applies to all labels, including interior edges. -/
theorem spacing1167 (W : Plan692 I D N) (freq : ℕ → D → ℝ)
    (κ M C : ℝ) (h₀ : W.l = freq 0)
    (hn : ∀ j : Fin W.bs.length, (W.bs.get j).l = freq (j.val+1))
    (hp : ∀ j : Fin (N+1), ∀ i, 0 < freq j.val i) :
    ∀ᶠ S : ℝ in atTop, ∀ t : ℝ, t ≤ C*S →
    let w := fun i => base1074 freq t S (align1074 W i) + κ*W.ρ i
    (∀ i, κ*M ≤ w i) ∧
      ∀ i k, W.l k < W.l i → κ*M ≤ w (W.e i) - w (W.e k) := by
  obtain ⟨A,hA⟩ := column_upper fun i => (κ*M - κ*W.ρ (W.e i)) / W.l i
  obtain ⟨B,hB⟩ := column_upper fun q : Fin W.bs.length × D =>
    (κ*M - κ*W.ρ ((W.bs.get q.1).e q.2)) / (W.bs.get q.1).l q.2
  obtain ⟨G,hG⟩ := column_upper fun q : D × D =>
    (κ*M - κ*W.ρ (W.e q.1) + κ*W.ρ (W.e q.2)) / (W.l q.1 - W.l q.2)
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop (C+1),
    eventually_ge_atTop A, eventually_ge_atTop B, eventually_ge_atTop G]
      with S hs hc ha hb hg t ht w
  have hstep : S ≤ S^2 - t := by
    linarith only [mul_le_mul_of_nonneg_right hc hs,ht]
  have head₀ (i : D) : 0 < W.l i := by rw [h₀]; exact hp 0 i
  have head (i : D) : w (W.e i) = (S^2-t)*W.l i + κ*W.ρ (W.e i) := by
    dsimp only [w]
    rw [root1074,base1074,h₀]
  constructor
  · intro j
    obtain ⟨a,rfl⟩ := W.labels.surjective j
    rcases a with i | ⟨k,i⟩
    · change κ*M ≤ w (W.e i)
      rw [head,← sub_le_iff_le_add]
      exact (div_le_iff₀ (head₀ i)).mp ((hA i).trans (ha.trans hstep))
    · have hpos : 0 < (W.bs.get k).l i := by
        rw [hn]
        exact hp (Fin.cast W.len k).succ i
      change κ*M ≤ base1074 freq t S (align1074 W ((W.bs.get k).e i)) +
        κ*W.ρ ((W.bs.get k).e i)
      rw [next1074,base1074,Fin.val_cast,← hn,← sub_le_iff_le_add]
      exact (div_le_iff₀ hpos).mp ((hB (k,i)).trans hb)
  · intro i k hik
    have hh : κ*M - κ*W.ρ (W.e i) + κ*W.ρ (W.e k) ≤ (S^2-t) * (W.l i - W.l k) :=
      (div_le_iff₀ (sub_pos.mpr hik)).mp ((hG (i,k)).trans (hg.trans hstep))
    rw [head,head]
    linarith only [hh]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.spacing1167
