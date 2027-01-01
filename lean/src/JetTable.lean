import JetFamily
import ChangeImage

/-! A simultaneous jet table with one evaluation point per row.
The map to the truncated target uses numerator rows. The pivot reads
divide by the denominators, whose evaluations are nonzero. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
variable {p : Nat.Primes} {F : Fontaine p} {S ι : Type} [CommRing S] {m : ℕ}

structure Table (F : Fontaine p) (S : Type) [CommRing S] (ι : Type) (m : ℕ) where
  up : F.A →+* S
  slot : ι → ℕ
  pt : ι → SymStep.Point p S
  restrict : ∀ i a, (pt i).θ (up a) = F.atShift (slot i) a
  row : ι → Fin m → S
  den : ι → S
  hn : ∀ i, (pt i).θ (den i) ≠ 0

namespace Table
variable (B : Table F S ι m)

def eval : (Fin m → S) →ₗ[S] (ι → S) where
  toFun u i := Change.dot (B.row i) u
  map_add' u v := funext fun i => Change.dot_add (B.row i) u v
  map_smul' c u := funext fun i => Change.dot_mul (B.row i) u c

def request (k : ι → ℕ) := (reduceAt (fun i => (B.pt i).ξ) k).comp B.eval

abbrev Q (k : ι → ℕ) := Target (fun i => (B.pt i).ξ) k ⧸ LinearMap.range (B.request k)

def OldKer (k : ι → ℕ) (u : Fin m → S) : Prop :=
  ∀ j, (B.pt j).ξ ^ k j ∣ Change.dot (B.row j) u

def read (k : ι → ℕ) (i : ι) (u : Fin m → S) :=
  Change.output (B.pt i) (k i) (B.den i) (Change.dot (B.row i) u)

def values (k : ι → ℕ) (i : ι) : Set ℝ :=
  {r | ∃ u, B.OldKer k u ∧ B.read k i u ≠ 0 ∧ ord p (B.read k i u) = r}

theorem mk_eq_iff (P : SymStep.Point p S) (a b : S) :
    Jet.mk P.ξ 1 a = Jet.mk P.ξ 1 b ↔ P.θ a = P.θ b := by
  rw [← sub_eq_zero,← map_sub,mk_zero_iff,pow_one,← P.ker,map_sub,sub_eq_zero]

theorem request_zero (k : ι → ℕ) (u : Fin m → S) :
    B.request k u = 0 ↔ B.OldKer k u :=
  reduce_zero_iff (fun i => (B.pt i).ξ) k (B.eval u)

variable [DecidableEq ι]
theorem drop_request (k : ι → ℕ) (i : ι) :
    (dropAt (fun j => (B.pt j).ξ) k i).comp (B.request (bump k i)) = B.request k := by
  apply LinearMap.ext
  intro u
  exact drop_reduce (fun j => (B.pt j).ξ) k i (B.eval u)

def pivotMap (k : ι → ℕ) (i : ι) :=
  OneLayer.pivot (B.request (bump k i)) (dropAt (fun j => (B.pt j).ξ) k i)
    (atLayer (x := fun j => (B.pt j).ξ) k i (B.pt i).reg)

theorem mem_pivot (k : ι → ℕ) (i : ι) (a : S) :
    Jet.mk (B.pt i).ξ 1 a ∈ LinearMap.range (B.pivotMap k i) ↔
      ∃ u, B.OldKer k u ∧ (B.pt i).θ a = B.read k i u * (B.pt i).θ (B.den i) := by
  have key (u : Fin m → S)
      (h : u ∈ LinearMap.ker ((dropAt (fun j => (B.pt j).ξ) k i).comp
        (B.request (bump k i)))) :
      B.pivotMap k i ⟨u,h⟩ = Jet.mk (B.pt i).ξ 1 a ↔
        (B.pt i).θ a = B.read k i u * (B.pt i).θ (B.den i) := by
    have hu : B.OldKer k u := by
      rw [LinearMap.mem_ker,B.drop_request,B.request_zero] at h
      exact h
    let d := Change.divide (B.pt i) (k i) (Change.dot (B.row i) u)
    have hv : B.eval u i = (B.pt i).ξ ^ k i * d :=
      Change.divided (B.pt i) (k i) (hu i)
    have he : B.pivotMap k i ⟨u,h⟩ = Jet.mk (B.pt i).ξ 1 d :=
      atLayer_reduce (x := fun j => (B.pt j).ξ) k i (B.pt i).reg (B.eval u) d h hv
    rw [he,mk_eq_iff,read,Change.output,div_mul_cancel₀ _ (B.hn i)]
    exact eq_comm
  constructor
  · rintro ⟨⟨u,h⟩,he⟩
    refine ⟨u,?_,(key u h).mp he⟩
    rwa [LinearMap.mem_ker,B.drop_request,B.request_zero] at h
  · rintro ⟨u,hu,he⟩
    have h : u ∈ LinearMap.ker ((dropAt (fun j => (B.pt j).ξ) k i).comp
        (B.request (bump k i))) := by
      rw [LinearMap.mem_ker,B.drop_request,B.request_zero]
      exact hu
    exact ⟨⟨u,h⟩,(key u h).mpr he⟩

end Table
end
end Global366.Jet
#print axioms Global366.Jet.Table.mk_eq_iff
#print axioms Global366.Jet.Table.request_zero
#print axioms Global366.Jet.Table.drop_request
#check Global366.Jet.Table.mem_pivot
#print axioms Global366.Jet.Table.mem_pivot
