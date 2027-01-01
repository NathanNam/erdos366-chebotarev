import SK1063End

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


open Real Finset Asymptotic Sensor
attribute [local instance] Cone.costs
set_option maxHeartbeats 950000
set_option maxRecDepth 37000
variable {ι κ U : Type} {u : Ultrafilter ι} {v : Ultrafilter κ} [Fintype U]
    {C : ι → Series v} {T : ι → κ → Type}
    [∀ i j, Finite (T i j)] [∀ i j, Nonempty (T i j)]
    (Γ : ∀ i, ProbeCalculus.Internal.Ctx (C i) (T i)) (I : Sector)
    (Y : ι → Type) [∀ i, Finite (Y i)] [∀ i, Nonempty (Y i)] (h : U → ℝ)
    (f g : ∀ i j, Body ((C i).lab j) (T i j × (U → Y i)))

theorem smaller1064 (hle : ∀ᶠ i in u, ∀ᶠ j in v, f i j ≤ g i j)
    (w : ι → κ → ℝ) (b : ι → ℝ) (E : ℝ) :
    let F := fun i => sensor1037 I (fun _ => Y i) h (Γ i) (f i)
    let G := fun i => sensor1037 I (fun _ => Y i) h (Γ i) (g i)
    ((∀ᶠ i in u, Tendsto (G i) v (𝓝 (real1046 v (G i))) ∧
       Tendsto (w i) v (𝓝 (real1046 v (w i)))) ∧
      Tendsto (fun i => max (real1046 v (G i) - b i - real1046 v (w i) - E) 0) u (𝓝 0)) →
    (∀ᶠ i in u, Tendsto (F i) v (𝓝 (real1046 v (F i))) ∧
       Tendsto (w i) v (𝓝 (real1046 v (w i)))) ∧
      Tendsto (fun i => max (real1046 v (F i) - b i - real1046 v (w i) - E) 0) u (𝓝 0) := by
  intro F G H
  have H' : ∀ᶠ i in u, Tendsto (F i) v (𝓝 (real1046 v (F i))) ∧
      real1046 v (F i) ≤ real1046 v (G i) := by
    filter_upwards [hle,H.1] with i hi ht
    have hlo : Asymptotic.const v (I.mass * log (Nat.card (Y i)) * ∑ k, h k) ≤ Asymptotic.mk v (F i) := by
      rw [← Asymptotic.mk_const]
      exact mk_mono ((Γ i).sep.mono fun j hj => floor1045 I h ((Γ i).A j) hj (f i j))
    have hhi : Asymptotic.mk v (F i) ≤ Asymptotic.const v (real1046 v (G i)) := by
      rw [← mk_eq_const.mpr ht.1]
      apply mk_mono
      filter_upwards [hi,(Γ i).sep] with j hj he
      exact sub_le_sub (Costs.cost_mono _ (sep1008 h he (f i j)) (sep1008 h he (g i j))
        (add_le_add le_rfl hj)) le_rfl
    have hf : Asymptotic.const v (real1046 v (F i)) = Asymptotic.mk v (F i) := const_st hlo hhi
    exact ⟨mk_eq_const.mp hf.symm, const_le.mp (hf.le.trans hhi)⟩
  refine ⟨(H'.and H.1).mono fun _ ht => ⟨ht.1.1,ht.2.2⟩, ?_⟩
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds H.2
    (.of_forall fun _ => le_max_right ..)
    (H'.mono fun _ hi => max_le_max (sub_le_sub_right (sub_le_sub_right
      (sub_le_sub_right hi.2 _) _) _) le_rfl)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.smaller1064
