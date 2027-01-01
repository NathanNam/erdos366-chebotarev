import Z19FlagPair
import S14AddHeights

namespace Erdos366.Aligned
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open Global366 Global366.SymStep Global366.Jet OAI.NumberTheory.Beal.Jets NumberField
open Global366.Jet.L62 Global366.Jet.L63 Erdos366.Layer Erdos366.FiniteImage Erdos366.FrameCost

open Set Filter
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Cone Erdos366.Columns Erdos366.Action Erdos366.Cyclic
open Erdos366.Drop

open OAI.NumberTheory.Transcendence.Arith OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.Jets.Build OAI.NumberTheory.ABC.Witt
open Erdos366.Jets Erdos366.Flag
attribute [local instance] Erdos366.Columns.library_profiles
open Erdos366.Diagonal Erdos366.Sep
open Erdos366.Rho Erdos366.Bands MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    {Z : ScaledModel v κ} {s : Set ℝ} {l d m k n J : ℕ}
    {E : Type} [Field E] [NumberField E] {α : Type}

theorem high_fit (f : α → ℝ → ℝ) (S : Finset α) (hs : S.Nonempty)
    (hf : ∀ i, Fits Z n (zoomed v.resPrime κ d (f i))) :
    Fits Z n (zoomed v.resPrime κ d (Sep.high S f)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i U _ ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      simpa [Sep.high] using hf i
    · have ht := ih h
      rw [Sep.high,dite_eq_left h] at ht
      rw [Sep.high,dite_eq_left hs,Finset.sup'_insert h]
      exact Cyclic.join_fit (hf i) ht

/-- Joining the reads of the same reduced flag amounts to taking
the coordinatewise maximum of their fitted profiles. -/
theorem flag_join (I : Sector) (M : Matrix (Fin m) (Fin m) (𝓞 E)) (b : Plane)
    (f : α → Fin m → ℝ → ℝ) (S : Finset α) (hs : S.Nonempty)
    (hf : ∀ i j, Fits Z (l+1) (zoomed v.resPrime κ d (f i j))) :
    flagRead Z I (l+1) d M b (fun j => Sep.high S (fun i => f i j)) =
      stack b S (fun i => flagRead Z I (l+1) d M b (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert i U _ ih =>
    rcases U.eq_empty_or_nonempty with h|h
    · subst U
      simp [Sep.high,stack]
    · have ht (j : Fin m) := high_fit (fun a => f a j) U h (fun a => hf a j)
      have hh := (flag_pair I M b (f i) _ (hf i) ht).trans (congrArg
        (fun Q => flagRead Z I (l+1) d M b (f i) ⊔ Q) (ih h))
      simp only [Sep.high,stack,dite_eq_left h] at hh
      simp only [Sep.high,stack,dite_eq_left hs,Finset.sup'_insert h]
      exact hh

end
end Erdos366.Aligned
