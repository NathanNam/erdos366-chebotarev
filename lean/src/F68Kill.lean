import F68Cut

namespace Erdos366.Frob
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 650000
open Set Filter

open OAI.NumberTheory.Beal OAI.NumberTheory.Transcendence.Arith
open OAI.NumberTheory.Beal.Cone OAI.NumberTheory.Beal.Profile
open OAI.NumberTheory.Beal.ProbeCalculus
open OAI.NumberTheory.Beal.Jets OAI.NumberTheory.Beal.Jets.Build
open OAI.NumberTheory.ABC.Witt MeasureTheory
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
variable (Z : ScaledModel v κ) {I : Sector} {f : ℝ → ℝ}
local notation "p" => v.resPrime.val
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62 Global366.Jet.L63
open Erdos366.Columns NumberField
attribute [local instance] Erdos366.Columns.library_profiles


open Erdos366.Jets Erdos366.Action
open Erdos366.Cyclic Erdos366.Rho Erdos366.Sep
variable {E : Type} [Field E] [NumberField E] {n N l L m M j k c J d : ℕ} {b : Set ℝ}
variable {Z} {u : Tilt v.resPrime}

variable {α β γ : (prism v.resPrime).R E} {X r : ℝ} {g : ℝ → ℝ}

variable (Z) (E : Type) [Field E] [NumberField E]
variable (B : Frame Z (l+1) m b) (I : Sector)

/-- The constant ceiling annihilates the whole master. This only
needs one containment, and so covers null bands as well. -/
theorem block_cut (hu : u ≠ 0)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :
    cutoff v.resPrime ((prism v.resPrime).R E) u ∈
      ann (action Z E (l+1) m) (multi Z E (block B I hx)) := by
  unfold action
  rw [restrict_ann,Ideal.mem_comap]
  change wrap E (prism v.resPrime).A
    (algebraMap (prism v.resPrime).A ((prism v.resPrime).R E) (L62.bracket _ u)) ∈ _
  rw [wrap_left]
  apply left_kill
  rw [mem_ann,star_of_eq _ _ (on_bracket Z _ _ u)]
  exact block_killed B I hx hu

variable {E}
variable [IsGalois ℚ E] {s t : ℤ} {G H : Fontaine.Branch v.resPrime E}

/-- Apply the ideal inclusion to a single common master. No equality
of annihilators and no additivity or positivity of capacity are used. -/
theorem under_cut (hne : (s,G) ≠ (t,H)) (hu : u ≠ 0) (hk : 1 ≤ k) (hkj : k ≤ j)
    (hd : nu v.resPrime u ≤ ((j-k+1:ℕ):ℝ) * contact s G t H)
    (P : BProbe Z.series I (fun i => Over E (T Z (l+1) i)))
    (hp : cutoff v.resPrime ((prism v.resPrime).R E) u ∈ ann (action Z E (l+1) m) P) :
    (action Z E (l+1) m).ker ((slotXi (prism v.resPrime) t H)^k) P ≤
      (action Z E (l+1) m).ker ((slotXi (prism v.resPrime) s G)^j) P := by
  have hin := Jets.sufficient hne hu hu hk hkj (le_min le_rfl hd)
  have ha := ((inclusion s G t H hu hu j hk).mp hin).2
  exact (ker_test _ _ _ _).mpr ⟨Coeff.ker_le _ _ _,kill_pair _ _ _ _ hp ha⟩

end
end Erdos366.Frob
