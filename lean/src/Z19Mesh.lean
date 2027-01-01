import Z19Gain
import Y69Limit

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
    (B : Frame Z (l+1) d s) (I : Sector)
    {E : Type} [Field E] [NumberField E] [IsGalois ℚ E]
local notation "p" => v.resPrime.val

variable {f g : ℝ → ℝ} {β : Type}
    (e : E →+* ℂ_[v.resPrime]) (σ : β → E ≃ₐ[ℚ] E) (q : β → ℕ)
    (A : β → Fin m → 𝓞 E) (a : ℝ) (U : List β)
variable {ε : ℝ}

theorem charge_le (E : Type) [Field E] [NumberField E] (n : ℕ)
    (hs : IsBand s) (hε : 0 < ε) (hg : Window 0 g) (hf : Window 0 f)
    (h : ∀ r, 0 < r → g r ≤ f r + Columns.level s ε r) :
    charge E n g f ≤ (Fintype.card (Over.Ix E):ℝ) * n * (ε * width s) := by
  unfold charge
  refine mul_le_mul_of_nonneg_left (sub_le_iff_le_add.mpr ?_) (by positivity)
  rw [add_comm]
  refine integral_round hs (hg.sup hf) hf hε ?_
  intro r hr
  exact max_le (h r hr) (le_add_of_nonneg_right ((level_window hs hε.le).le hr))

theorem charge_zero (E : Type) [Field E] [NumberField E] (n : ℕ)
    (h : ∀ r, 0 < r → g r ≤ f r) : charge E n g f = 0 := by
  have he : (g ⊔ f) =ᵐ[logHaar] f :=
    logHaar_ae_pos.mono (fun r hr => max_eq_right (h r hr))
  rw [charge,integral_congr_ae he,sub_self,mul_zero]

theorem sum_charge (E : Type) [Field E] [NumberField E] (n : ℕ)
    {G F : β → ℝ → ℝ} (hs : IsBand s) (hε : 0 < ε)
    (hg : ∀ j, Window 0 (G j)) (hf : ∀ j, Window 0 (F j))
    (h : ∀ j r, 0 < r → G j r ≤ F j r + Columns.level s ε r) :
    (U.map (fun j => charge E n (G j) (F j))).sum ≤
      U.length * ((Fintype.card (Over.Ix E):ℝ) * n * (ε * width s)) := by
  induction U with
  | nil => simp
  | cons i U ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,
      one_mul,add_comm]
    exact add_le_add ih (charge_le E n hs hε (hg i) (hf i) (h i))

end
end Erdos366.Aligned
