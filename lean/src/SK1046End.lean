import SK1045End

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


open Finset Real Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs
set_option maxHeartbeats 850000
set_option maxRecDepth 32000
variable {ι κ : Type} {u : Ultrafilter ι} {v : Ultrafilter κ}

def real1046 (v : Ultrafilter κ) (f : κ → ℝ) : ℝ :=
  Asymptotic.st (Asymptotic.mk v f)

theorem limits1046 (f g : ι → κ → ℝ) (b : ι → ℝ) (E : ℝ)
    (hlo : ∀ᶠ i in u, ∃ a : ℝ, Asymptotic.const v a ≤ Asymptotic.mk v (f i))
    (hn : ∀ i, 0 ≤ Asymptotic.mk v (g i))
    (hhi : ∃ B : ℝ, Asymptotic.mk (tensor u v) (fun j => g j.1 j.2) ≤
      Asymptotic.const (tensor u v) B)
    (h : Asymptotic.mk (tensor u v) (fun j => f j.1 j.2) -
       Asymptotic.mk (tensor u v) (fun j => b j.1) -
       Asymptotic.mk (tensor u v) (fun j => g j.1 j.2) ≤ Asymptotic.const (tensor u v) E) :
    let c := fun i => real1046 v (f i) - b i - real1046 v (g i)
    (∀ᶠ i in u, Tendsto (f i) v (𝓝 (real1046 v (f i))) ∧
      Tendsto (g i) v (𝓝 (real1046 v (g i)))) ∧
    Tendsto (fun i => max (c i - E) 0) u (𝓝 0) := by
  intro c
  obtain ⟨B,hB⟩ := hhi
  let F := fun i => Asymptotic.mk v (f i)
  let G := fun i => Asymptotic.mk v (g i)
  have hG : Asymptotic.pack u v G ≤ Asymptotic.pack u v (fun _ => Asymptotic.const v B) := by
    unfold G
    rwa [pack_const_const,pack_mk]
  have hc : Asymptotic.pack u v (fun i => F i - Asymptotic.const v (b i) - G i) ≤
      Asymptotic.pack u v (fun _ => Asymptotic.const v E) := by
    unfold F G
    rw [pack_sub,pack_sub,pack_const_const,pack_mk,pack_mk]
    simp_rw [← Asymptotic.mk_const,pack_mk]
    exact h
  have ht : ∀ᶠ i in u, F i = Asymptotic.const v (real1046 v (f i)) ∧
      G i = Asymptotic.const v (real1046 v (g i)) := by
    filter_upwards [hlo, pack_le.mp hG 1 one_pos, pack_le.mp hc 1 one_pos] with i hl hg hh
    obtain ⟨a,ha⟩ := hl
    rw [← map_add] at hg
    have he := (const_st_of_nonneg (hn i) hg).symm
    refine ⟨(const_st ha (b:=E+1+real1046 v (g i)+b i) ?_).symm,he⟩
    change G i = Asymptotic.const v (real1046 v (g i)) at he
    rw [he] at hh
    rw [map_add,map_add,map_add]
    exact sub_le_iff_le_add.mp (sub_le_iff_le_add.mp hh)
  refine ⟨ht.mono fun i hi => ⟨mk_eq_const.mp hi.1,mk_eq_const.mp hi.2⟩, ?_⟩
  have h' : Asymptotic.mk u c ≤ Asymptotic.mk u (fun _ => E) := by
    apply (pack_const_le u v).mp
    refine le_trans (pack_mono ?_) hc
    filter_upwards [ht] with i hi
    dsimp only [c]
    rw [hi.1,hi.2,map_sub,map_sub]
  apply mk_eq_const.mp
  rw [mk_max, mk_sub, max_eq_right (by simpa [Asymptotic.mk_const] using sub_nonpos.mpr h'), Asymptotic.mk_const]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.real1046
#print axioms Erdos366.Skeleton.Neutral.limits1046
