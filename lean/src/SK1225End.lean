import SK1224End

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

open WindowPrice
variable {Y : Type} [Finite Y] [Nonempty Y] {A₀ : Env Y} (w v' : Win K A₀)

theorem actual1225 (hv : v.resPrime ∈ P₀) (B : Band) (h b off α β s : ℝ)
    (hc : v'.cut = w.cut)
    (hx : ∀ z, (v'.x z:K) / (v'.d:K) = (w.x z:K) / (w.d:K))
    (ho : off + 2*|v'.slope v κ+s|/B.lo ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (T : Read M.series (fun _ => A₀))
      (r : ∀ k, Body (M.series.lab k) Y) (z : ℝ) (f g e : M.I → M.B),
    (T.raise (b+S)).Realizes r → 0 ≤ z →
    (∀ᶠ k in M.U, (r k).Sep ∧ r k + Body.tap (M.series.lab k) (up z) id = r k) →
    (∀ᶠ m in M.u, (M.lab m).av (f m) = exp (-((S^2*B.lo+α) / M.b m))) →
    (∀ᶠ m in M.u, (M.lab m).av (g m) = exp (-((S^2*B.lo+α+s) / M.b m))) →
    (∀ᶠ m in M.u, (M.lab m).av (e m) = exp (-((S^2*B.lo+α+(S*B.hi+β)) / M.b m))) →
    (s = 0 → ∀ᶠ m in M.u, g m = f m) →
    let q := max 0 (-s)
    let c := v'.slope v κ+s
    let t₀ := terminal1201 (S^2) S (S^2*B.lo+α) (S*B.hi+β) q
    let h₀ := tops1211 v'.cut h off
    let a₀ := fun j => h₀ j+S
    let R := raw1223 P₀ M ι₀ a₀ t₀ f g e v'.d (fun _ y => M.emb (v'.x y)) r
    let L := lab1216 (p:=v'.cut.parts) P₀ M v'.cut.I (fun _ => A₀)
    let E := Asymptotic.mk M.U (fun k => (R k).cost (L k)) -
      (seeds1203 P₀ M a₀).cost - (base1163 v'.cut.I P₀ M t₀).cost -
      debit1214 M S B h₀ - ((T ⊔ w.read M B (h-b) (w.slope v κ+s)).raise (b+S)).cost
    Asymptotic.const M.U (st E) = E ∧
      |st E + w.cut.I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))| ≤ ε := by
  have hl : lifts982 (L:=M) v'.cut.I (fun _ => A₀) (fun _ y => M.emb (v'.x y))
      (fun k y => M.glob k (v'.x y)) := by
    refine .of_forall fun k => ⟨v'.typed.post (fun x => M.emb (x:𝓞 K)),fun y => ?_⟩
    exact ⟨M.emb_mem (v'.x y) _ _,M.red_emb ..⟩
  have hk := ordinary1215 P₀ M ι₀ w v' hv B h b off α β s (max 0 (-s)) hc hx ho ε hε
  filter_upwards [hk,eventually_gt_atTop (1:ℝ),eventually_gt_atTop ((max 0 (-s)-α)/B.lo),
    eventually_gt_atTop (-β/B.hi),
    eventually_all.mpr (fun j => eventually_gt_atTop (-(tops1211 v'.cut h off j)))]
    with S k hs hs₁ hs₂ hs₃ T r z f g e hT hz hr hf hg he hg₀ q c t₀ h₀ a₀ R L E
  have hB : 0 < S*B.hi+β := by
    linarith only [(div_lt_iff₀ (B.pos.trans B.lt)).mp hs₂]
  have ht : t₀.Valid := by
    refine ⟨?_, fun _ => le_rfl,fun _ => add_nonneg hB.le (le_max_left ..)⟩
    change 0 < S^2*B.lo+α-max 0 (-s)
    linarith only [(div_lt_iff₀ B.pos).mp (hs₁.trans_le (show S ≤ S^2 by nlinarith))]
  have ha : ∀ j, 0 ≤ a₀ j := fun j => by
    change 0 ≤ tops1211 v'.cut h off j + S
    linarith only [hs₃ j]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := fixed1224 P₀ M ι₀ a₀ t₀ v'.cut.partition_parts
    f g e v'.d _ _ s hB v'.ne hf hg he hg₀ ht rfl ha hl hT z hz hr
  specialize k T _ _ _ h₁ h₂ h₃
  dsimp only at k
  rw [h₄] at k
  exact k

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.actual1225
