import SK1166Lower
import SK1166Upper
import SK1166Limit
import SK1162Taps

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


open Finset Sensor Profile Asymptotic ScaledModel Gauss
attribute [local instance] Cone.costs Test1162.fx Test1162.nx OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 1650000
set_option maxRecDepth 145000
variable {K : Type} [Field K] [NumberField K] {b : ℕ} {T' : Fin b → Test1162 K}
    (A₀ : Cascade1162 T')
    {G₀ : Type} [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    {η : K →+* G₀} {S₀ : Gauss.System η} (Z : Gauss.Zoom S₀)
    (κ₀ : ℝ) (P : Finset Nat.Primes)


theorem scope1166 (w : FinPlace K)
    (Q : ∀ {r : ℝ} (L : ScaledModel w r), (G₀ →+* L.B) → (ℝ → ℕ → L.B) → Prop)
    (h : ∀ {r : ℝ} (L : ScaledModel w r) (σ : G₀ →+* L.B) (V : ℝ → ℕ → L.B),
      (∀ m d i, (L.lab m).av (V d i) = Real.exp (-d)) → Q L σ V) :
    localScope1162 Z w κ₀ Q := by
  constructor
  · exact h _ _ _ (fun m => S₀.generic_lab (Z.cold w m))
  · intro hk z
    exact h _ _ _ (fun m => S₀.generic_lab (z m))

theorem proof55 : spectral55 Z A₀ κ₀ P := by
  intro _ _
  have hn : NeZero A₀.n := ⟨A₀.hn.ne'⟩
  have hm : NeZero A₀.m := ⟨A₀.hm.ne'⟩
  obtain ⟨r,hr,htap⟩ := source56 T'
  let top := fun z : Fin A₀.n × Fin A₀.m => |(T' (A₀.page z.1)).h (A₀.col z.1 z.2)|
  obtain ⟨i,_,hi⟩ := exists_max_image univ top univ_nonempty
  let α := max r (top i)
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

  obtain ⟨i₀,_,hmin⟩ := Finset.exists_min_image univ (A₀.edge 0) univ_nonempty
  let r₀ := A₀.edge 0 i₀ / 3
  have h₀ : 0 < r₀ := div_pos (hl 0 i₀) (by norm_num)
  have hlow (k : Fin (A₀.n+1)) (i : Fin A₀.m) : 2*r₀ ≤ A₀.edge k i := by
    have hm₀ : A₀.edge 0 i₀ ≤ A₀.edge k i :=
      (hmin i (mem_univ i)).trans ((hO i).monotone (Fin.zero_le _))
    dsimp only [r₀]
    linarith only [hm₀,hl 0 i₀]
  let F := reserve977 α 1 r₀ (Fintype.card (Fin A₀.m))
  let B := width977 α 1 r₀ (Fintype.card (Fin A₀.m))
  have hf : α ≤ F := le_add_of_nonneg_right (by positivity)
  let E₁ := pay1166 A₀.sector A₀.n (Fintype.card (Fin A₀.m)) (2*α)
  let E₂ := A₀.sector.mass * (Fintype.card (Fin A₀.m) * ((2:ℝ) * ((A₀.n+1:ℕ):ℝ) * (4*(4*B)^2)))
  let E₃ := max E₁ E₂
  have hE : 0 ≤ E₁ := by
    have : 0 ≤ A₀.sector.mass := MeasureTheory.measureReal_nonneg
    unfold E₁ pay1166 rate1166
    positivity
  refine ⟨E₃,hE.trans (le_max_left ..),?_⟩
  filter_upwards [upper1166 A₀.edge r₀ α C (fun k => A₀.distinct k.succ)
    h₀ ha hC hO hlow,eventually_gt_atTop (2*(2*(2*α))),eventually_ge_atTop (C+1)]
    with S hS hss hsc w hp
  have hs : 0 ≤ S := by linarith only [ha,hss]
  refine scope1166 Z κ₀ w _ ?_
  intro κ L σ U hav0 T₀ tF tX Δ v₁ hΔ lab _ d V M Y x sen
  let Γ : ProbeCalculus.Internal.Ctx L.series T₀ :=
    { A := fun z => (Δ z.1).A z.2
      b := fun z => (Δ z.1).b z.2
      sep := by
        rw [L.eventually_iff]
        exact .of_forall fun m => (Δ m).sep }
  have sl : ProbeCalculus.Internal.Ctx.Slices (L:=fun m => (L.lab m).series)
      (u:=L.u) Γ Δ := .of_forall fun _ _ => ⟨rfl,rfl⟩
  have ht : start1162 A₀ S ≤ C*S := mul_le_mul_of_nonneg_right (neg_le_abs _) hs
  have hh (k : Fin A₀.n) (a : Fin A₀.m) :
      |levels1162 A₀ S k a - clock967 (start1162 A₀ S) S k.castSucc| ≤ α := by
    rw [levels1162,add_sub_cancel_left]
    exact (hi (k,a) (mem_univ _)).trans (le_max_right _ _)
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
    have hav := htap S w κ L T₀ Γ Δ v₁ sl hΔ (A₀.page k)
    refine (hav.map (fun _ y => η (arg1162 (T' (A₀.page k)) (A₀.col k a) y))).cool ?_
    apply Eventually.of_forall
    intro z u
    simp only [temp_up,clock56]
    exact sub_le_sub_left hra _

  let t := start1162 A₀ S
  let H := levels1162 A₀ S
  let data := signal1162 A₀ η
  let X := values1035 data
  let p := actual1035 data v₁
  let g := fun (k : Fin A₀.n) (i : Fin A₀.m) (z : X) => z.val (k,i)
  let proj := fun _ : L.ι => (id : X → X)
  let s := max t ((A₀.n:ℝ)*S + F) - t
  have hb : (A₀.n:ℝ)*S + α ≤ t+s := by
    have hmax := le_max_right t ((A₀.n:ℝ)*S + F)
    unfold s
    linarith only [hf,hmax]
  have hpos : 0 ≤ s := sub_nonneg.mpr (le_max_left ..)
  have hH : t + S ≤ S^2 := by
    change t ≤ C*S at ht
    linarith only [ht,mul_le_mul_of_nonneg_right hsc hs]
  obtain ⟨hlocal,hfloor⟩ := assignment1035 data v₁ A₀.sector t S α F hs hf hg hat
  have ha₀ : Γ.At (fun _ => up (-s)) p := by
    refine hfloor.cool (.of_forall fun _ _ => ?_)
    simp only [temp_up,s]
    linarith only [le_max_right t ((A₀.n:ℝ)*S+F)]
  have hinst (k : Fin A₀.n) (i : Fin A₀.m) (z : X) : IsIntegral ℤ (g k i z) := by
    rcases z with ⟨_,z,rfl⟩
    exact hint k i z
  have hV (k i) : ∀ᶠ m in L.u, (L.lab m).av (V k i m) =
      Real.exp (-(d k * A₀.edge k i/L.b m)) := .of_forall fun m => hav0 m _ _
  have hUp := hS K w κ L A₀.sector (∀ u, (T' u).X) P G₀ σ t ht H hh
    T₀ Γ v₁ data hg hint hat V hV
  have himp : (fun i j : Fin A₀.m => Classical.propDecidable (i = j)) = (inferInstance : DecidableEq (Fin A₀.m)) :=
    Subsingleton.elim _ _
  rw [himp] at hUp
  have hDown := lower1166 (M:=L) (θ:=t) (s:=s) (S:=S) A₀.edge H P σ g hp ha hss hb hpos hH hl hO hh
    (assign1029 (t:=s) hlocal ha₀ (by simp)) hinst hat V hV

  let a := clock967 (N:=A₀.n) t S
  let levels := fun z : Fin (A₀.n+1) × Fin A₀.m => height961 H a z.1 z.2
  let r' := fun i => baseline952 (S^2) (fun k => height961 H a k i) (fun k => d k * A₀.edge k i)
  let n₀ := fun k i => letter998 (L:=L) (X:=fun _ => X) P G₀ σ Y (k,i) false
  let x₀ := fun (k : Fin A₀.n) i (j : L.ι) (z : X × (Y → alphabet998 L P j)) =>
    σ (g k i z.1) + n₀ k.castSucc i j z
  let z₀ := raw983 (L:=L) x₀ (n₀ (Fin.last A₀.n)) M
  let q := fun j => ∑ i, (finite991 (L.series.lab j)
    (fun z : T₀ j × (Y → alphabet998 L P j) => V 0 i j.1 * z₀ 0 i j (p j z.1,z.2))
    (last999 (L.b j.1))).atSite (up (S^2))
  have hminus : Asymptotic.const L.U (-(E₃/S)) ≤ Asymptotic.const L.U (-(E₁/S)) :=
    Asymptotic.const_le.mpr (neg_le_neg (div_le_div_of_nonneg_right (le_max_left ..) hs))
  have hplus : Asymptotic.const L.U (A₀.sector.mass * (Fintype.card (Fin A₀.m) *
      ((2:ℝ) * ((A₀.n+1:ℕ):ℝ) * (4*(4*B)^2/S)))) ≤ Asymptotic.const L.U (E₃/S) := by
    apply Asymptotic.const_le.mpr
    simpa only [E₂,mul_div_assoc] using div_le_div_of_nonneg_right
      (show E₂ ≤ E₃ from le_max_right ..) hs
  have lim := floorLimits1166 A₀.sector σ proj A₀.edge H g hl P levels r' s hlocal ha₀ sl q (E₃/S)
    (hminus.trans hDown) (hUp.trans hplus)
  let e := fun j (u : T₀ j × (Y → alphabet998 L P j)) => (p j u.1,u.2)
  have hz := pullPower1166 (M:=L) e x₀ (n₀ (Fin.last A₀.n)) M 0
  have he : raw983 (L:=L) (X:=fun j => T₀ j × (Y → alphabet998 L P j)) x
      (fun i => letter998 (L:=L) (X:=T₀) P G₀ σ Y (Fin.last A₀.n,i) false) M 0 =
      fun i j u => z₀ 0 i j (p j u.1,u.2) :=
    funext fun i => funext fun j => funext fun u => hz i j u
  have hsen : sen = fun m => sensor1037 A₀.sector (fun j => alphabet998 L P (m,j)) levels (Δ m)
      (fun j => q (m,j)) := by
    funext m
    simp only [sen,sensor1162,he,q,levels,a,H,t,Y]
  rw [hsen]
  exact lim


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.scope1166
#print axioms Erdos366.Skeleton.Neutral.proof55
