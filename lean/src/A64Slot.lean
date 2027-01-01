import A64Tensor
import A64Colon
import A64Pair

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 255000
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


open Erdos366.Jets
variable {E : Type} [Field E] [NumberField E] {n l m j k : ℕ} {b : Set ℝ}
variable {Z} (B : Frame Z (l+1) m b)
variable {s t : ℤ} {g h : Fontaine.Branch v.resPrime E}
variable {u d : Tilt v.resPrime}

theorem multi_mono (E : Type) [Field E] [NumberField E] {P Q : BProbe Z.series I (T Z n)}
    (hp : P ≤ Q) : multi Z E P ≤ multi Z E Q := by
  apply BProbe.le_iff.mpr
  intro Ω x hx
  obtain ⟨ht,hq⟩ := (has_multi Z).mp hx
  exact (has_multi Z).mpr ⟨ht,fun d => (hq d).mono (BProbe.raw_mono hp)⟩

variable [IsGalois ℚ E]

def jetProbe (I : Sector) (s : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {x : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m)) :=
  (action Z E (l+1) m).ker ((slotXi (prism v.resPrime) s g)^j) (multi Z E (block B I hx))

theorem below (I : Sector) (s : ℤ) (g : Fontaine.Branch v.resPrime E) (j : ℕ)
    {x X : ℝ} (hx : x ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hX : X ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (he : x ≤ X) :
    jetProbe B I s g j hx ≤ multi Z E (block B I hX) :=
  (Coeff.ker_le _ _ _).trans (multi_mono E (block_mono B I hX hx he))

theorem ann_jet (I : Sector) (hb : 0 < width b) (s : ℤ) (g : Fontaine.Branch v.resPrime E)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m)) (hu : u ≠ 0)
    (hE : (p:ℝ)^s * nu v.resPrime u ≤ (n:ℝ)*Real.log p) (hl : j+n-1 ≤ l+1) :
    ann (action Z E (l+1) m) (jetProbe B I s g j hx) = slotJet s g u j := by
  obtain ⟨η,hη⟩ := jet_colon s g hu hE hl
  refine recover_pair _ (cutoff v.resPrime ((prism v.resPrime).R E) u)
    ((slotXi (prism v.resPrime) s g)^j) η (multi Z E (block B I hx))
    (stable_multi Z E _ (stable_one Z I (fit B hx))) ?_ ?_
  · rw [tensor_ann B E I hb hx hu]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [tensor_ann B E I hb hx hu]
    exact hη

theorem test (I : Sector) (hb : 0 < width b) (s : ℤ) (g : Fontaine.Branch v.resPrime E)
    (t : ℤ) (h : Fontaine.Branch v.resPrime E)
    (hx : nu v.resPrime u ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hy : nu v.resPrime d ∈ Icc 0 (ceiling v.resPrime (l+1) m))
    (hu : u ≠ 0) (hd : d ≠ 0) (hk : 1 ≤ k)
    (hE : max ((p:ℝ)^s * nu v.resPrime u) ((p:ℝ)^t * nu v.resPrime d) ≤
      (n:ℝ)*Real.log p)
    (hl : max j k+n-1 ≤ l+1) :
    Supplies (jetProbe B I s g j hx).raw (jetProbe B I t h k hy).raw ↔
      slotJet s g u j ≤ slotJet t h d k := by
  have hU := ann_jet B I hb s g hx hu (le_trans (le_max_left ..) hE) (j := j) (by omega)
  have hV := ann_jet B I hb t h hy hd (le_trans (le_max_right ..) hE) (j := k) (by omega)
  rw [supply_iff]
  change jetProbe B I t h k hy ≤ jetProbe B I s g j hx ↔ _
  constructor
  · intro hp
    rw [← hU,← hV]
    exact reverse_ann _ hp
  · intro hle
    obtain ⟨he,hc⟩ := (inclusion s g t h hu hd j hk).mp hle
    rw [← hV] at hc
    exact (ker_test _ _ _ _).mpr ⟨below B I t h k hy hx he,hc⟩

end
end Erdos366.Action
