import SK1234End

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


open Real Finset LocalModel Profile Sensor Asymptotic ScaledModel
attribute [local instance] Cone.costs OAI.NumberTheory.Beal.bose
set_option maxHeartbeats 18000000
set_option maxRecDepth 62000

variable {A : Type} [Field A] [CharZero A] [IsAlgClosed A]
    (I : Sector)
    (P₀ : Finset Nat.Primes)

open Asymptotic ScaledModel
variable {K : Type} [Field K] [NumberField K] {v : FinPlace K} {κ : ℝ}
    (M : ScaledModel v κ) (ι₀ : A →+* M.B)


open Sensor World
open ProbeCalculus.Internal.Ctx WindowPrice.Mux.Schedule.Run
variable {p : Finset Sector} (a : ↥p → ℝ) (d : ℝ) (t : Curve 0)
    {I : Sector} (hp : I.Partition p) (u : ∀ k, M.R k)
    {X D : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
    [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
    {A₀ : ∀ k, Env (X k)} {Γ : ProbeCalculus.Internal.Ctx M.series D}
    {p₀ : ∀ k, D k → X k}

theorem cancel1235 (V U R G H : Asymptotic M.U) (f g : ↥p → Asymptotic M.U)
    (e : V = R + G + H + ∑ j, f j) :
    V - G - H - (∑ j, g j) - U = R-U + ∑ j, (f j - g j) := by
  rw [e,Finset.sum_sub_distrib]
  abel

theorem adjust1235 (hv : v.resPrime ∈ P₀) (hne : Nonempty ↥p)
    (B : Band) (b α β c q C : ℝ) (h : ↥p → ℝ)
    (ha : |b| + 2*|α|/B.lo ≤ C) (hb : |b| + 2*|β|/B.lo ≤ C)
    (ht : ∀ j, |h j-b| + 2*|c|/B.lo ≤ C)
    (hx : ∀ j, |h j| + 2*|α+c|/B.lo ≤ C)
    (hz : ∀ j, |h j| + 2*|β-c|/B.hi ≤ C) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B)
      {X : M.ι → Type} [∀ k, Finite (X k)] [∀ k, Nonempty (X k)]
      {A₀ : ∀ k, Env (X k)}
    (x : ∀ k, X k → M.R k), (∀ᶠ k in M.U, (A₀ k).Typed I (x k)) → ∀ {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} {p₀ : ∀ k, D k → X k}, Γ.Assigns A₀ p₀ → ∀ (v₀ v₁ v₂ : ∀ k, M.R k),
    M.Val v₀ q → M.Val v₁ (c+q) → M.Val v₂ (S*B.hi+β+q) →
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let a₀ := fun j => h j+S
    let Q := transcript1213 (A₀:=A₀) P₀ M ι₀ a₀ t₀ v₁ I (fun _ => v₂)
      (fun k z => v₀ k * x k z) ⊥
    let Δ := Γ.shift (fun _ => up (b+S))
    let F := (Δ.prod (base M.series (env1203 (p:=p) P₀ M))).prod
      (base M.series (env1163 I P₀ M 0))
    let r := ProbeCalculus.Internal.grid (ProbeCalculus.Internal.grid p₀
      (fun k => @id (space1203 (p:=p) P₀ M k))) (fun k => @id (vec1163 P₀ M 0 k))
    let E := F.eval Q r - (seeds1203 P₀ M a₀).cost - (base1163 I P₀ M t₀).cost -
      debit1214 M S B h - Γ.eval (band1210 (A₀:=A₀) M hp B b c h x) p₀
    Asymptotic.const M.U (st E) = E ∧
      |st E + I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ I.mass * (48*C^2/S) := by
  filter_upwards [total1232 (v:=v) (κ:=κ) hp B b α β c C h ha hb ht hx hz,
    eventually_gt_atTop ((q-α)/B.lo), eventually_gt_atTop (1:ℝ),
    eventually_gt_atTop (-b),eventually_all.mpr (fun j => eventually_gt_atTop |h j|)]
    with S e hs₁ hs₂ hs₃ hs₄ M ι₀ X _ _ A₀ x hy D _ _ Γ p₀ hΓ v₀ v₁ v₂ hv₀ hv₁ hv₂ t₀ a₀ Q Δ F r E
  have hs : S ≤ S^2 := by nlinarith
  have hs' : 0 < S^2+S := by linarith
  have h₀ : 0 ≤ b+S := by linarith
  have he : t₀.Valid := by
    refine ⟨?_,fun _ => le_rfl,fun _ => hv₂.nonneg⟩
    change 0 < S^2*B.lo+α-q
    linarith only [(div_lt_iff₀ B.pos).mp (hs₁.trans_le hs)]
  have e₀ := exact1233 P₀ M ι₀ hp v₀ hv hne B S b α β c q h he
    (fun j => by linarith only [(abs_lt.mp (hs₄ j)).1])
    (fun j => by linarith only [(abs_lt.mp (hs₄ j)).2,hs]) hs' h₀ v₁ v₂ hv₁ hv₂ hv₀ x hy hΓ
  have k := e M x hy hΓ
  dsimp only at e₀ k
  unfold E debit1214
  rw [cancel1235 M _ _ _ _ _
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi α β c))
    (fun j : ↥p => toll M j.val (lidCost1196 (S^2) S (h j) B.lo B.hi 0 0 0)) e₀]
  exact k

open WindowPrice 
variable {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y} (w v' : Win K A₀)
theorem ordinary1235 (hv : v.resPrime ∈ P₀) (B : Band) (h b off α β s q : ℝ)
    (hc : v'.cut = w.cut)
    (hx : ∀ z, (v'.x z:K) / (v'.d:K) = (w.x z:K) / (w.d:K))
    (ho : off + 2*|v'.slope v κ+s|/B.lo ≤ b)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B) {D : M.ι → Type} [∀ k, Finite (D k)] [∀ k, Nonempty (D k)]
      {Γ : ProbeCalculus.Internal.Ctx M.series D} {p₀ : ∀ k, D k → Y}, Γ.Assigns (fun _ => A₀) p₀ → ∀ (u u₁ u₂ : ∀ k, M.R k),
    M.Val u q → M.Val u₁ (v'.slope v κ+s+q) → M.Val u₂ (S*B.hi+β+q) →
    let c := v'.slope v κ+s
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let h₀ := tops1211 v'.cut h off
    let a₀ := fun j => h₀ j+S
    let Q := transcript1213 (A₀:=fun _ => A₀) P₀ M ι₀ a₀ t₀ u₁ v'.cut.I (fun _ => u₂)
      (fun k z => u k * M.glob k (v'.x z)) ⊥
    let Δ := Γ.shift (fun _ => up (b+S))
    let F := (Δ.prod (base M.series (env1203 (p:=v'.cut.parts) P₀ M))).prod
      (base M.series (env1163 v'.cut.I P₀ M 0))
    let r := ProbeCalculus.Internal.grid (ProbeCalculus.Internal.grid p₀
      (fun k => @id (space1203 (p:=v'.cut.parts) P₀ M k))) (fun k => @id (vec1163 P₀ M 0 k))
    let E := F.eval Q r - (seeds1203 P₀ M a₀).cost - (base1163 v'.cut.I P₀ M t₀).cost -
      debit1214 M S B h₀ - Γ.eval (w.read M B (h-b) (w.slope v κ+s)) p₀
    Asymptotic.const M.U (st E) = E ∧
      |st E + w.cut.I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ ε := by
  obtain ⟨C,ha,hb,ht,hu,hz⟩ :=
    allowance1215 B (tops1211 v'.cut h off) b α β (v'.slope v κ+s)
  have hy := adjust1235 (A:=A) (κ:=κ) P₀ v'.cut.partition_parts hv ⟨⟨_,v'.cut.mem_parts⟩⟩
    B b α β (v'.slope v κ+s) q C _ ha hb ht hu hz
  have hm := congrArg (fun J : Cut => J.I.mass) hc
  filter_upwards [hy,eventually_gt_atTop (0:ℝ),
    eventually_gt_atTop (w.cut.I.mass * (48*C^2) / ε)] with S e hs he M ι₀ D _ _ Γ p₀ hΓ u u₁ u₂ h₁ h₂ h₃
  specialize e M ι₀ _ (Win.glob_typed (L:=M) v') hΓ u u₁ u₂ h₁ h₂ h₃
  dsimp only at e ⊢
  rw [target1211 M v' B b _ h off _ le_rfl ho,
      reclear1169 M w v' hc hx,hm] at e
  refine ⟨e.1,e.2.trans ?_⟩
  rw [← mul_div_assoc,div_le_iff₀ hs,mul_comm ε S]
  exact ((div_lt_iff₀ hε).mp he).le



end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.cancel1235
#print axioms Erdos366.Skeleton.Neutral.adjust1235
#print axioms Erdos366.Skeleton.Neutral.ordinary1235
