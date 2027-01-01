import SK1174Move
import SK1174Exact
import SK1106End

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
    {φ : InfinitePlace K → (K →+* ℂ)} (W : Partition1162 T' φ)
    {G₀ : Type} [Field G₀] [CharZero G₀] [IsAlgClosed G₀]
    (P : Finset Nat.Primes)


theorem installed1174 (η : K →+* G₀) (a : Fin W.k) :
    let A₀ := W.c a
    let D := fun i => Fin (W.c i).m
    let N := fun i => (W.c i).n
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ s : ℝ in atTop,
  ∀ w : FinPlace K, w.resPrime ∈ P → ∀ (r : ℝ) (M : ScaledModel w r) (ι : G₀ →+* M.B),
      ∀ (U : M.ι → Type) [∀ j, Finite (U j)] [∀ j, Nonempty (U j)]
        (Δ : ∀ m, ProbeCalculus.Internal.Ctx (M.lab m).series (fun j => U (m,j)))
        (p : ∀ j, U j → ∀ u, (T' u).X), extends1162 M s Δ T' p →
      ∀ (var : ℝ → ℕ → M.B) (_ : ∀ j r n, (M.lab j).av (var r n) = Real.exp (-r))
        (J : M.I → Type) [∀ j, Finite (J j)] (n : M.I → ℕ)
        (freq : ∀ i, ℕ → D i → ℝ) (t : Fin W.k → ℝ)
        (_ : ∀ k : Fin (A₀.n+1), freq a k.val = A₀.edge k) (_ : t a = start1162 A₀ s)
        (ε : ℝ) (y : ∀ j, J j → ℝ) (f : ∀ j, Mark1106 D (n j) → ℝ),
      let v' := fun k i j => roots1098 N (⟨ι,var⟩ : Arena G₀ M.B) freq t s (M.b j) ε (y j) (f j) a i k
      let A := fun (k : Fin A₀.n) (m : M.I) => Matrix.diagonal (fun i => v' k.succ i m)
      let Y := Fin (A₀.n+1) × Fin A₀.m
      let x := fun k i j (z : U j × (Y → alphabet998 M P j)) =>
        ι (signal1162 A₀ η k i (p j z.1)) +
          letter998 (L:=M) (X:=U) P G₀ ι Y (k.castSucc,i) false j z
      let sen := sensor1162 A₀ M ι s Δ P x A (v' 0)
      ∀ᶠ a : ℝ in atBot, compare1162 A₀ M s P M.u sen
        (windows1162 A₀ M ι s Δ p η a) (fun z => |z|) C := by
  intro A₀ D N
  obtain ⟨C,hC,h⟩ := moving1174 A₀ P η
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with s hs w hw r M ι U _ _ Δ p hΔ var hv J _ n freq t hf ht ε y f v'
  apply hs w hw r M ι U Δ p hΔ v'
  intro k i
  refine .of_forall fun j => ?_
  have he := exact1174 N (⟨ι,var⟩ : Arena G₀ M.B) freq t s (M.b j) ε (y j) (f j)
    (M.lab j).av (hv j) a i k
  rw [ht,hf k] at he
  exact he

end
end Erdos366.Skeleton.Neutral
#print axioms Erdos366.Skeleton.Neutral.installed1174
