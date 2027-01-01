import SK1217End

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


def localTaps1218 (k : M.ι) : Body (M.series.lab k) (space1203 (p:=p) P₀ M k) :=
  ∑ j : ↥p, (Body.tap (M.series.lab k) (up (a j)) (id : alphabet998 M P₀ k → _)).comap
    (fun x => x j)

def terminalTap1218 (k : M.ι) : Body (M.series.lab k) (vec1163 P₀ M 0 k) :=
  ∑ j : Fin (0+1), (Body.tap (M.series.lab k) (up (t.level j))
    (id : alphabet998 M P₀ k → _)).comap (fun x => x j)

theorem local1218 (ha : ∀ j, 0 ≤ a j) :
    (seeds1203 P₀ M a).Realizes (localTaps1218 P₀ M a) := by
  have h (j : ↥p) : (Read.raise ⊥ (a j) : Read M.series (atom1163 j.val P₀ M)).Realizes
      (fun k => Body.tap (M.series.lab k) (up (a j)) id) := by
    rw [Read.raise_bot (ha j)]
    exact Read.realizes_tap ..
  exact Read.realizes_finset_sup (d:=univ) (A:=env1203 (p:=p) P₀ M)
    (R:=fun j : ↥p => (Read.raise ⊥ (a j) : Read M.series (atom1163 j.val P₀ M)).comap
      (fun _ x => x j))
    (b:=fun j k => (Body.tap (M.series.lab k) (up (a j))
      (id : alphabet998 M P₀ k → _)).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))

theorem terminal1218 (I : Sector) (ht : t.Valid) :
    (base1163 I P₀ M t).Realizes (terminalTap1218 P₀ M t) := by
  have h (j : Fin (0+1)) :
      (Read.raise ⊥ (t.level j) : Read M.series (atom1163 I P₀ M)).Realizes
      (fun k => Body.tap (M.series.lab k) (up (t.level j)) id) := by
    rw [Read.raise_bot (ht.level j)]
    exact Read.realizes_tap ..
  exact Read.realizes_finset_sup (d:=univ) (A:=env1163 I P₀ M 0)
    (R:=fun j : Fin (0+1) => (Read.raise ⊥ (t.level j) : Read M.series (atom1163 I P₀ M)).comap
      (fun _ x => x j))
    (b:=fun j k => (Body.tap (M.series.lab k) (up (t.level j))
      (id : alphabet998 M P₀ k → _)).comap (fun x => x j))
    (fun j _ => (h j).comap (.of_forall fun _ _ _ _ hr => hr j))

variable (u₀ u₁ u₂ : M.I → M.B)

def physical1218 (x : ∀ k, X k → M.B) (U : M.I → M.B)
    (b : ∀ k, Body (M.series.lab k) (X k)) (k : M.ι) :
    Body (M.series.lab k) (sample1216 (X:=X) (p:=p) P₀ M k) :=
  ((b k).comap Prod.fst + (localTaps1218 P₀ M a k).comap Prod.snd).comap Prod.fst +
    ((terminalTap1218 P₀ M t k).comap Prod.snd +
      (finite991 (M.series.lab k) (fun z => U k.1 * wire1216 P₀ M ι₀ u₀ u₁ u₂ x k z)
        (last999 (M.b k.1))).atSite (up t.H))

include hp in
theorem hardware1218 {x : ∀ k, X k → M.B} {x' : ∀ k, X k → M.R k}
    (hx : lifts982 (L:=M) I A₀ x x')
    (h₀ : ∀ᶠ m in M.u, u₀ m ∈ (M.lab m).O)
    (h₁ : ∀ᶠ m in M.u, u₁ m ∈ (M.lab m).O)
    (h₂ : ∀ᶠ m in M.u, u₂ m ∈ (M.lab m).O)
    (ht : t.Valid) (ha : ∀ j, 0 ≤ a j) (U : M.I → M.B)
    (hU : ∀ᶠ m in M.u, (M.lab m).av (U m) = exp (-(t.Q/M.b m)))
    {T : Read M.series A₀} {b : ∀ k, Body (M.series.lab k) (X k)} (hT : T.Realizes b) :
    (transcript1213 P₀ M ι₀ a t (fun k => M.red k (u₁ k.1)) I
      (fun _ k => M.red k (u₂ k.1)) (fun k z => M.red k (u₀ k.1) * x' k z) T).Realizes
      (physical1218 P₀ M ι₀ a t u₀ u₁ u₂ x U b) := by
  have hl := local1218 P₀ M a ha
  have hr := terminal1218 P₀ M t I ht
  let B := env1203 (p:=p) P₀ M
  let Z := fun k => (A₀ k).prod (B k)
  have hm := (hT.comap (B:=Z) (.of_forall fun _ => Env.local_fst)).sup
    (hl.comap (.of_forall fun _ => Env.local_snd))
  let Y := lab1216 (p:=p) P₀ M I A₀
  have hn := send1217 P₀ M ι₀ t hp u₀ u₁ u₂ hx h₀ h₁ h₂ ht.Q U hU
  exact (hm.comap (B:=Y) (.of_forall fun _ => Env.local_fst)).sup
    ((hr.comap (B:=Y) (.of_forall fun _ => Env.local_snd)).sup hn)

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.localTaps1218
#print axioms Erdos366.Skeleton.Neutral.terminalTap1218
#print axioms Erdos366.Skeleton.Neutral.local1218
#print axioms Erdos366.Skeleton.Neutral.terminal1218
#print axioms Erdos366.Skeleton.Neutral.physical1218
#print axioms Erdos366.Skeleton.Neutral.hardware1218
