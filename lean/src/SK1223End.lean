import SK1222End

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


variable (f g w : M.I → M.B) (D₀ : 𝓞 K)

def direct1223 (x : ∀ k, X k → M.B) (k : M.ι)
    (z : sample1216 (X:=X) (p:=p) P₀ M k) :=
  f k.1 * x k z.1.1 + g k.1 * M.emb D₀ *
    (∑ j : ↥p, letter1216 P₀ M ι₀ k (z.1.2 j)) +
    w k.1 * letter1216 P₀ M ι₀ k (z.2 0)

omit [∀ k, Finite (X k)] [∀ k, Nonempty (X k)] in
theorem factor1223 (x : ∀ k, X k → M.B) (U : M.I → M.B)
    (k : M.ι) (h : U k.1 ≠ 0) :
    (fun z => U k.1 * wire1216 (p:=p) P₀ M ι₀ (fun j => f j/U j)
      (fun j => g j/U j*M.emb D₀) (fun j => w j/U j) x k z) =
      direct1223 P₀ M ι₀ f g w D₀ x k := by
  funext z
  unfold wire1216 direct1223
  rw [← Finset.mul_sum,Fin.sum_univ_one]
  change U k.1 * (f k.1 / U k.1 * x k z.1.1 +
      g k.1 / U k.1 * M.emb D₀ * (∑ j : ↥p, letter1216 P₀ M ι₀ k (z.1.2 j)) +
      w k.1 / U k.1 * letter1216 P₀ M ι₀ k (z.2 0)) = _
  field_simp

def raw1223 (x : ∀ k, X k → M.B)
    (b : ∀ k, Body (M.series.lab k) (X k)) (k : M.ι) :
    Body (M.series.lab k) (sample1216 (X:=X) (p:=p) P₀ M k) :=
  ((b k).comap Prod.fst + (localTaps1218 P₀ M a k).comap Prod.snd).comap Prod.fst +
    ((terminalTap1218 P₀ M t k).comap Prod.snd +
      (finite991 (M.series.lab k) (direct1223 P₀ M ι₀ f g w D₀ x k)
        (last999 (M.b k.1))).atSite (up t.H))

omit [∀ k, Nonempty (X k)] in
theorem rawCost1223 (I : Sector) (A₀ : ∀ k, Env (X k)) (x : ∀ k, X k → M.B) (U : M.I → M.B)
    (b : ∀ k, Body (M.series.lab k) (X k))
    (h : ∀ᶠ m in M.u, U m ≠ 0) :
    let R := physical1218 P₀ M ι₀ a t (fun j => f j/U j)
      (fun j => g j/U j*M.emb D₀) (fun j => w j/U j) x U b
    let G := raw1223 P₀ M ι₀ a t f g w D₀ x b
    let L := lab1216 (p:=p) P₀ M I A₀
    Asymptotic.mk M.U (fun k => (R k).cost (L k)) =
      Asymptotic.mk M.U (fun k => (G k).cost (L k)) := by
  intro R G L
  apply Asymptotic.mk_congr
  unfold Filter.EventuallyEq
  rw [M.eventually_iff]
  filter_upwards [h] with m hm
  refine .of_forall fun j => ?_
  dsimp only [R,G,physical1218,raw1223]
  rw [factor1223 (p:=p) P₀ M ι₀ f g w D₀ x U (m,j) hm]

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.direct1223
#print axioms Erdos366.Skeleton.Neutral.factor1223
#print axioms Erdos366.Skeleton.Neutral.raw1223
#print axioms Erdos366.Skeleton.Neutral.rawCost1223
