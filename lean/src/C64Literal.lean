import C64Simple
import C64Digit

namespace Erdos366.Columns
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1400000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) [Z.WindowLaws] {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val

def literal (n : ℕ) (j : Z.ι) : ZMod (p^n) →+ T Z n j :=
  (ZMod.castHom (ringChar.dvd (t_cast Z n j)) (T Z n j)).toAddMonoidHom

theorem literal_last (I : Sector) (k : ℕ) (h : Fits Z (k+1) f)
    {s : Set ℝ} (hi : Inside p s) (hs : ∀ r, 0 < r → r ∉ s → f r = 0) :
    (∫ r, f r ∂logHaar) ≤ (stage ((master Z I h).pull (literal Z (k+1))) (fun _ => p) k).cap := by
  let g := fun r => f (((p:ℝ)^k)⁻¹ * r)
  have hp := one_pos.trans (prime_gt v.resPrime)
  have hd := inv_pos.mpr (pow_pos hp k)
  have hg : Window 0 g := h.win.dilate hd
  obtain ⟨l,hl,hφ⟩ := simple_labels Z hg (hi.dilate hd)
    (fun _ hr hne => hs _ (mul_pos hd hr) hne) I
  let z : ∀ _ : Z.ι, ZMod p → ZMod (p^(k+1)) := fun _ x => x.val
  have hz : ∀ᶠ j in Z.U, ∀ x : ZMod p,
      literal Z (k+1) j ((p:ZMod (p^(k+1)))^k * z j x) =
        W.map (Red.mk p) (W.final (l j x)) := by
    filter_upwards [hφ] with j hj
    intro x
    change (ZMod.castHom (ringChar.dvd (t_cast Z (k+1) j)) (T Z (k+1) j)) ((p:ZMod (p^(k+1)))^k * (x.val : ZMod (p^(k+1)))) = _
    rw [map_mul,map_pow,map_natCast,map_natCast,W.map_final,hj,
      W.p_pow_final Red.cast_self,mul_comm]
    simpa using (map_nsmul (W.final («p» := p) (n := k)) x.val (1 : Red p (Z.R j))).symm
  let M := stage ((master Z I h).pull (literal Z (k+1))) (fun _ => p) k
  have hw : (Z.win I .id 0 g).len = BProbe.scale Z.U I (∫ r, f r ∂logHaar) := by
    rw [← Probe.cap_zero,Z.win_cap_zero hg,BProbe.scale_apply]
    unfold g
    rw [logHaar_integral_mul hd]
    change Asymptotic.const Z.U (Nat.card Unit * I.mass * _) = _
    simp
  rw [← BProbe.scale_le Z.U I,← hw,← hl,BProbe.scale_cap]
  refine le_trans (read_compare _ M.raw l z ?_) (read_bound M.raw M.floor z)
  intro Ω x ht ha hx
  have hy : Ω.Has (Probe.tap 0 : Probe Z.series I Z.R) (fun j ω => l j (x j ω)) :=
    World.has_tap.mpr ⟨ht.map l,ha.map l⟩
  have e := Z.view_pull_final («p» := p) (c := .full I) (n := k) h.win.toRadial
  rw [Z.view_full,Z.view_full,up_zero] at e
  unfold g
  rw [← e,← descend Z h]
  refine World.has_pull.mpr ⟨hy,World.has_pull.mpr ⟨BProbe.tap_map hy _,?_⟩⟩
  exact (World.has_pull.mp (World.has_pull.mp hx).2).2.congr (hz.mono fun _ hj => funext fun _ => hj _)

end
end Erdos366.Columns
