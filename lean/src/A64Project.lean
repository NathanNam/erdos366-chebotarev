import A64Test
import A64Stable

namespace Erdos366.Action
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 220000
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

variable {E : Type} [Field E] [NumberField E] {n k m : ℕ} {s : Set ℝ}

variable {R : Type} [CommRing R] (φ : R →+* GermRing Z.U.toFilter (T Z n))
variable (P : BProbe Z.series I (T Z n))

theorem project_zero (z : ∀ i, Over E (T Z n i)) (d : Over.Ix E)
    (ha : (multi Z E P).pull (mult z) = ⊥) :
    P.pull (mult (fun i => Over.proj d (z i))) = ⊥ := by
  refine test_coords P (multi Z E P) z _ (fun _ a => Over.l a)
    (fun _ a => Over.proj d a) (fun _ _ hx => ((has_multi Z).mp hx).2 d) ?_ ha
  intro j a
  rw [mul_comm,Over.proj_l_mul,mul_comm]

theorem project_kill {a : Over E R}
    (ha : a ∈ ann (chooseRep (extend φ E)) (multi Z E P)) (d : Over.Ix E) :
    Over.proj d a ∈ ann (chooseRep φ) P := by
  obtain ⟨z,hz,hp⟩ := coord_eval φ E a
  rw [mem_ann,star_of_eq (extend φ E) (multi Z E P) hz.symm] at ha
  rw [mem_ann,star_of_eq φ P (hp d).symm]
  exact project_zero Z P z d ha

theorem left_kill (E : Type) [Field E] [NumberField E] {a : R}
    (ha : a ∈ ann (chooseRep φ) P) :
    Over.l a ∈ ann (chooseRep (extend φ E)) (multi Z E P) := by
  obtain ⟨z,hz⟩ := GermRing.surj _ (φ a)
  have he : extend φ E (Over.l a) = GermRing.mk _ (fun j => Over.l (z j)) := by
    rw [extend_left,← hz,GermRing.map_mk]
  rw [mem_ann,star_of_eq _ _ hz.symm] at ha
  rw [mem_ann,star_of_eq _ _ he,← le_bot_iff]
  apply BProbe.le_iff.mpr
  intro Ω x hx
  have ht : Ω.Has (Probe.tap 0 : Probe Z.series I _) x := hx
  refine BProbe.has_pull.mpr ⟨hx,(has_multi Z).mpr ⟨BProbe.tap_map ht _,fun d => ?_⟩⟩
  have hl := BProbe.tap_map (Y := T Z n) ht (fun _ => Over.proj d)
  have hh := (BProbe.has_pull.mp (hl.mono (BProbe.raw_mono ha.le))).2
  refine hh.congr (Eventually.of_forall fun j => funext fun ω => ?_)
  exact (Over.proj_l_mul d (z j) (x j ω)).symm

theorem ann_tensor (E : Type) [Field E] [NumberField E] :
    ann (chooseRep (extend φ E)) (multi Z E P) = (ann (chooseRep φ) P).map Over.l := by
  refine le_antisymm ?_ (Ideal.map_le_iff_le_comap.mpr fun _ h => left_kill Z φ P E h)
  intro a ha
  rw [← Over.sum a]
  exact Ideal.sum_mem _ fun d _ => Ideal.mul_mem_right _ _
    (Ideal.mem_map_of_mem _ (project_kill Z φ P ha d))

end
end Erdos366.Action
