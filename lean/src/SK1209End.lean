import SK1208End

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


theorem lift1209 (ht : t.Valid) (ha : ∀ j, 0 ≤ a j) (hd : 0 ≤ d)
    {b q : ℝ} (hb : 0 ≤ b) (hu : M.Val u q)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (T : Read M.series A₀) :
    let y := fun k z => u k * x k z
    let P : Read M.series A₀ := univ.sup fun j : ↥p =>
      (M.view (focus1204 hp j) .id 0 (listen b q (crop1204 t.cap (a j) d))).read x
    T.raise b ⊔ capped1204 (A₀:=A₀) M a d t hp y = (T ⊔ P).raise b := by
  intro y P
  have hy : ∀ᶠ k in M.U, (A₀ k).Typed I (y k) :=
    hx.mono fun k h => h.post (fun z => u k * z)
  refine Read.ext fun W z hz => ?_
  rw [sees_sup,sees_raise hb,sees_raise hb,sees_sup]
  apply and_congr_right
  intro h
  refine (sees_finset_sup.trans (and_iff_right hz)).trans ?_
  refine Iff.trans ?_ (sees_finset_sup.trans (and_iff_right h.assigns)).symm
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  refine ((sees_read hy).trans (and_iff_right hz)).trans ?_
  refine Iff.trans ?_ ((sees_read hx).trans (and_iff_right h.assigns)).symm
  have he := h.assigns.zero.map x
  rw [shift_at,sub_neg_eq_add,zero_add] at he
  exact has_mul_iff (c:=focus1204 hp j) (radial1204 ht.radial_cap (ha j) hd)
    hb hu (hz.typed hx) he

def short1209 (H S b l u₀ α β c : ℝ) (h : ↥p → ℝ)
    (x : ∀ k, X k → M.R k) : Read M.series A₀ :=
  univ.sup fun j : ↥p =>
    (M.view (focus1204 hp j) .id 0 (clipped1198 H S (h j) b l u₀ α β c)).read x

theorem original1209 (H S b l u₀ α β c q : ℝ) (h : ↥p → ℝ)
    (ht : (terminal1201 H S (H*l+α) (S*u₀+β) q).Valid)
    (ha : ∀ j, 0 ≤ h j+S) (hd : 0 ≤ c+q) (hb : 0 ≤ b+S) (hu : M.Val u q)
    (x : ∀ k, X k → M.R k) (hx : ∀ᶠ k in M.U, (A₀ k).Typed I (x k))
    (T : Read M.series A₀) :
    let t₀ := terminal1201 H S (H*l+α) (S*u₀+β) q
    T.raise (b+S) ⊔ capped1204 (A₀:=A₀) M (fun j => h j+S) (c+q) t₀ hp
        (fun k z => u k * x k z) =
      (T ⊔ short1209 M hp H S b l u₀ α β c h x).raise (b+S) := by
  intro t₀
  refine (lift1209 M (fun j => h j+S) (c+q) t₀ hp u ht ha hd hb hu x hx T).trans ?_
  refine congrArg (fun R : Read M.series A₀ => (T ⊔ R).raise (b+S)) ?_
  unfold short1209
  refine Finset.sup_congr rfl fun j _ => ?_
  have hf := radial_listen hb hu.nonneg (radial1204 ht.radial_cap (ha j) hd)
  have he := depth1201 H S (h j) b l u₀ α β c q
  have he' : ∀ r, 0 < r → listen (b+S) q (crop1204 t₀.cap (h j+S) (c+q)) r =
      clipped1198 H S (h j) b l u₀ α β c r :=
    fun r hr => he r hr (ht.slope 0) (ha j) hd hb hu.nonneg
  have hg : Radial 0 (clipped1198 H S (h j) b l u₀ α β c) := by
    apply hf.of_le
    · unfold clipped1198
      fun_prop
    · exact fun _ _ => le_max_left ..
    exact fun r hr => (he' r hr).ge
  exact congrArg (fun p : Probe M.series I M.R => (p.read x : Read M.series A₀))
    (M.view_congr (c:=focus1204 hp j) (S:=.id) hf hg he')

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.lift1209
#print axioms Erdos366.Skeleton.Neutral.short1209
#print axioms Erdos366.Skeleton.Neutral.original1209
