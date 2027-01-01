import Z19Recombined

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
    {E : Type} [Field E] [NumberField E]
local notation "p" => v.resPrime.val
variable {f g : ℝ → ℝ}

theorem master_increase (hκ : 0 < κ)
    (hf : Fits Z n (zoomed v.resPrime κ k f))
    (hg : Fits Z n (zoomed v.resPrime κ k g))
    (h : ∀ u, 0 < u → f u ≤ g u) :
    Cyclic.pack E I hf ≤ Cyclic.pack E I hg := by
  have hd := div_pos (pow_pos (one_pos.trans (prime_gt v.resPrime)) k) hκ
  exact mono_multi Z E (fit_mono Z I hf hg (fun r hr => h _ (mul_pos hd hr)))

/-- Charge the error once per original profile. Jet correction and
restriction to the literal scalar both contract the master increment. -/
theorem jet_error (c : (prism v.resPrime).R E) (hκ : 0 < κ)
    (hf : Fits Z n (zoomed v.resPrime κ k f))
    (hg : Fits Z n (zoomed v.resPrime κ k g))
    (h : ∀ u, 0 < u → f u ≤ g u) :
    Rho.read I c hf ≤ Rho.read I c hg ∧
      (Rho.read I c hg).defect (Rho.read I c hf) ≤
        (Fintype.card (Over.Ix E):ℝ) * n *
          ((∫ u, g u ∂logHaar) - (∫ u, f u ∂logHaar)) := by
  let C := action Z E n k
  have hm := master_increase (E := E) I hκ hf hg h
  have hu := C.ker_mono c hm
  refine ⟨BProbe.pull_mono _ hu,(BProbe.defect_pull_le (overLit Z E n)
    (C.ker c (Cyclic.pack E I hg)) (C.ker c (Cyclic.pack E I hf))).trans ?_⟩
  rw [BProbe.defect_of_ge hu,C.cap_ker,C.cap_ker,Coeff.loss,Coeff.loss]
  have ht := BProbe.cap_mono (C.star_mono c hm)
  rw [Cyclic.pack_cap E I hκ hg,Cyclic.pack_cap E I hκ hf]
  linarith

end
end Erdos366.Aligned
