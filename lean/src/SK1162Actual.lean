import SK1162Source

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


open Finset Sensor Profile Asymptotic ScaledModel
attribute [local instance] Cone.costs Test1162.fx Test1162.nx
set_option maxHeartbeats 32000000
set_option maxRecDepth 100000

/-- Pass from a typed table to a cascade with no tap or slice premises. -/
theorem proveSource56 : sourcePerturbation56 := by
  intro K fK nK b T' A₀ δ R c hR hc
  have hn : NeZero A₀.n := ⟨A₀.hn.ne'⟩
  have hm : NeZero A₀.m := ⟨A₀.hm.ne'⟩
  obtain ⟨r,hr,htap⟩ := source56 T'
  let top := fun z : Fin A₀.n × Fin A₀.m => |(T' (A₀.page z.1)).h (A₀.col z.1 z.2)|
  let off := fun z : Fin (A₀.n+1) × Fin A₀.m => |δ z.1 z.2|
  obtain ⟨i,_,hi⟩ := exists_max_image univ top univ_nonempty
  obtain ⟨j,_,hj⟩ := exists_max_image univ off univ_nonempty
  let α := max r (max (top i) (off j))
  have hra : r ≤ α := le_max_left ..
  have ha := hr.trans hra
  let C := |((T' (A₀.page ⟨0,A₀.hn⟩)).level : ℝ)|
  have hC : 0 ≤ C := abs_nonneg _
  have hO (i : Fin A₀.m) : StrictMono fun k => A₀.edge k i := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro k
    obtain ⟨_,_,hl,hu⟩ := A₀.legs k i
    rw [← hl,← hu]
    exact ((T' (A₀.page k)).band (A₀.col k i)).lt
  have hl (k : Fin (A₀.n+1)) (i : Fin A₀.m) : 0 < A₀.edge k i := by
    refine lt_of_lt_of_le ?_ ((hO i).monotone (Fin.zero_le k))
    have he := (A₀.legs 0 i).2.2.1
    exact lt_of_lt_of_eq ((T' (A₀.page 0)).band (A₀.col 0 i)).pos he
  obtain ⟨F,B,hF,hB,h⟩ := proof56 A₀.edge R α c C A₀.distinct hR ha hc hC hO hl
  refine ⟨F,B,ha.trans hF,hB,?_⟩
  filter_upwards [h,eventually_ge_atTop (0:ℝ)] with S hS hs
  intro v κ L P G₀ iG iCh iA η σ T₀ tF tX Δ v₁ hΔ
  let Γ : ProbeCalculus.Internal.Ctx L.series T₀ :=
    { A := fun z => (Δ z.1).A z.2
      b := fun z => (Δ z.1).b z.2
      sep := by
        rw [L.eventually_iff]
        exact .of_forall fun m => (Δ m).sep }
  have sl : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series)
      (u:=L.u) Γ Δ := .of_forall fun _ _ => ⟨rfl,rfl⟩
  have ht : start1162 A₀ S ≤ C*S := mul_le_mul_of_nonneg_right (neg_le_abs _) hs
  have hd (k : Fin (A₀.n+1)) (a : Fin A₀.m) : |δ k a| ≤ α :=
    (hj (k,a) (mem_univ _)).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hh (k : Fin A₀.n) (a : Fin A₀.m) :
      |levels1162 A₀ S k a - clock967 (start1162 A₀ S) S k.castSucc| ≤ α := by
    rw [levels1162,add_sub_cancel_left]
    exact (hi (k,a) (mem_univ _)).trans ((le_max_left _ _).trans (le_max_right _ _))
  have hg (k : Fin A₀.n) (a : Fin A₀.m) :
      Γ.Typed A₀.sector (fun z x => signal1162 A₀ η k a (v₁ z x)) := by
    unfold ProbeCalculus.Internal.Ctx.Typed
    rw [L.eventually_iff]
    filter_upwards [hΔ] with m h₁
    filter_upwards [h₁] with z h₂
    intro x y he
    have H := h₂.1 he (A₀.page k)
    rw [← (A₀.legs k a).2.1] at H
    have heq := ((T' (A₀.page k)).w (A₀.col k a)).typed H
    simp only [signal1162,arg1162, heq]
  have hint (k : Fin A₀.n) (a : Fin A₀.m) (x : ∀ u, (T' u).X) :
      IsIntegral ℤ (signal1162 A₀ η k a x) :=
    ((A₀.legs k a).1.2 (x (A₀.page k))).map η.toIntAlgHom
  have hat (k : Fin A₀.n) (a : Fin A₀.m) :
      Γ.At (fun _ => up (clock967 (start1162 A₀ S) S k.castSucc - α))
        (fun z x => signal1162 A₀ η k a (v₁ z x)) := by
    have hav := htap S v κ L T₀ Γ Δ v₁ sl hΔ (A₀.page k)
    refine (hav.map (fun _ y => η (arg1162 (T' (A₀.page k)) (A₀.col k a) y))).cool ?_
    apply Eventually.of_forall
    intro z u
    simp only [temp_up,clock56]
    exact sub_le_sub_left hra _
  exact hS K v κ L A₀.sector (∀ u, (T' u).X) P G₀ σ (start1162 A₀ S) ht
    δ hd (levels1162 A₀ S) hh T₀ Γ v₁ (signal1162 A₀ η) hg hint hat Δ sl

example : sourcePerturbation56 := proveSource56

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.proveSource56
