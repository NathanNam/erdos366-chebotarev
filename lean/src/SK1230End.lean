import SK1229End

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
theorem adjusted1230 (hv : v.resPrime ∈ P₀) (B : Band) (h b off α β s : ℝ)
    (hc : v'.cut = w.cut)
    (hx : ∀ z, (v'.x z:K) / (v'.d:K) = (w.x z:K) / (w.d:K))
    (ho : off + 2*|v'.slope v κ+s|/B.lo ≤ b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ S : ℝ in atTop, ∀ (M : ScaledModel v κ) (ι₀ : A →+* M.B) (T : Read M.series (fun _ => A₀))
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
    let W := T ⊔ w.read M B (h-b) (w.slope v κ+s)
    ∃ δ : ℝ, |δ| ≤ ε ∧
      Asymptotic.mk M.U (fun k => (R k).cost (L k) -
        nominal1229 P₀ (M.lab k.1) (M.b k.1) S B h₀ - A₀.drift (up (b+S))) =
        W.cost + Asymptotic.const M.U
          (δ - w.cut.I.mass * (α/B.lo + β/B.hi + c*(1/B.lo-1/B.hi))) := by
  filter_upwards [actual1228 (A:=A) (κ:=κ) P₀ w v' hv B h b off α β s hc hx ho ε hε,
    eventually_gt_atTop (-b),
    eventually_all.mpr (fun j => eventually_gt_atTop (-(tops1211 v'.cut h off j)))]
    with S k hs ha M ι₀ T r z f g e hT hz hr hf hg he hg₀ q c t₀ h₀ a₀ R L W
  specialize k M ι₀ T r z f g e hT hz hr hf hg he hg₀
  dsimp only at k
  have hs' : 0 ≤ b + S := by linarith
  have ha' : ∀ j, 0 ≤ h₀ j + S := fun j => by
    change 0 ≤ tops1211 v'.cut h off j + S
    linarith only [ha j]
  have hN := accounting1229 P₀ M S B h₀ ha'
  rw [outer_mk] at hN
  rw [silent1229, sub_zero, Read.cost_raise _ hs', Read.cost_tap_drift hs'] at k
  refine ⟨_, k.2, ?_⟩
  rw [add_sub_cancel_right, k.1, Asymptotic.mk_sub, Asymptotic.mk_sub, hN]
  dsimp only [R,L,W,h₀,a₀,t₀,q]
  abel


end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.adjusted1230
