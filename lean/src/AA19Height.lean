import AA19Approx

namespace Erdos366.Cells
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open Set MeasureTheory
open OAI.NumberTheory.Beal.Profile Erdos366.Sep
open scoped Classical
variable {p : Nat.Primes} {β γ : Type}
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost
open Filter OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag Erdos366.Diagonal Erdos366.Rho Erdos366.Bands Erdos366.Aligned
attribute [local instance] Erdos366.Columns.library_profiles
variable [Fintype β] [Fintype γ]
variable (A : Family p β) (c : ℝ → γ)
    (hc : ∀ y, MeasurableSet {u | c u = y})
    (f : Cell A true γ → ℝ) {ε H : ℝ}

include hc
theorem base_near (hH : 0 ≤ H) (hε : 0 ≤ ε) (hf : ∀ i, 0 ≤ f i)
    (ha : ∀ i u, u ∈ piece c i → f i ≤ u*H ∧ u*H ≤ f i + ε) :
    Near (base p) H ε (onBase A c f) := by
  refine high_near _ _ (piece c) hH (some_cell A c)
    (fun i => level_window (band_piece hc i) (hf i))
    (fun _ _ h => indicator_of_notMem h _) ?_ ?_
  · simpa only [Finset.mem_univ,iUnion_true] using cover c A true
  · intro i u hu
    rw [Columns.level,indicator_of_mem hu]
    exact on_piece hu.1.1 hε (ha i u hu)

theorem label_near (hH : 0 ≤ H) (hε : 0 ≤ ε) (hf : ∀ i, 0 ≤ f i)
    (ha : ∀ i u, u ∈ piece c i → f i ≤ u*H ∧ u*H ≤ f i + ε) (j : β) :
    Near (A.active j) H ε (fromPieces A c f j) := by
  have : Nonempty γ := ⟨c 1⟩
  have hp := zero_lt_one.trans (Read366.pgt p)
  refine high_near _ _ (original c) hH (inhabited_fiber A j)
    (fun z => level_window (band_image (band_piece hc z.1) (zpow_pos hp _))
      (mul_nonneg (zpow_pos hp _).le (hf z.1)))
    (fun _ _ h => indicator_of_notMem h _) (fiber_union A true c j) ?_
  rintro z _ ⟨u,hu,rfl⟩
  have h := on_piece hu.1.1 hε (ha z.1 u hu)
  have he := congrFun (cancel_step (piece c z.1) (f z.1) (zpow_pos hp z.2.val.1)) u
  rw [Aligned.shifted,he,Columns.level,indicator_of_mem hu]
  exact h

end
end Erdos366.Cells
