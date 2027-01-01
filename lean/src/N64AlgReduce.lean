import N64Reduce
import N64AlgMap

namespace Erdos366.Drop
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
open Global366 Global366.SymStep Global366.Jet Global366.Jet.L62
open OAI.NumberTheory.Beal.Jets

variable {p : Nat.Primes} {z : Tilt p} {n : ℕ} {r s : Type}
variable {U : Submodule (Trunc p z n) (r → (Trunc p z n))}

/-- Any family of lifted columns may be tested before forming the span. -/
theorem span_le_lift (w : s → r → (prism p).A) :
    Submodule.span (Trunc p z n) (Set.range (fun j => red p z n r (w j))) ≤ U ↔
      ∀ j, w j ∈ liftU U := by
  rw [Submodule.span_le]
  exact Set.range_subset_iff

theorem lift_exists (hu : U.FG) :
    ∃ (k : ℕ) (w : Fin k → r → (prism p).A),
      Submodule.span (Trunc p z n) (Set.range (fun j => red p z n r (w j))) = U := by
  obtain ⟨k,v,hv⟩ := Submodule.fg_iff_exists_fin_generating_family.mp hu
  choose w hw using fun j => red_onto (v j)
  refine ⟨k,w,?_⟩
  simp_rw [hw]
  exact hv

variable [Fintype s]
def redMatrix (p : Nat.Primes) (z : Tilt p) (n : ℕ) (M : Matrix r s (prism p).A) :
    (s → (Trunc p z n)) →ₗ[(Trunc p z n)] (r → (Trunc p z n)) :=
  (M.map (Ideal.Quotient.mk (cutIdeal p (bracket p z) n))).mulVecLin

theorem red_mulVec (M : Matrix r s (prism p).A) (w : s → (prism p).A) :
    red p z n r (M.mulVec w) = redMatrix p z n M (red p z n s w) := by
  funext j
  exact RingHom.map_mulVec (Ideal.Quotient.mk (cutIdeal p (bracket p z) n)) M w j

theorem red_range (M : Matrix r s (prism p).A) :
    LinearMap.range (redMatrix p z n M) =
      Submodule.span (Trunc p z n) (Set.range (fun j => red p z n r (M.col j))) :=
  Matrix.range_mulVecLin _

theorem red_exists (hu : U.FG) :
    ∃ (k : ℕ) (M : Matrix r (Fin k) (prism p).A), LinearMap.range (redMatrix p z n M) = U := by
  obtain ⟨k,w,hw⟩ := lift_exists hu
  refine ⟨k, Matrix.of (fun i j => w j i), ?_⟩
  rw [red_range]
  exact hw

theorem fg_range (f : (s → Trunc p z n) →ₗ[(Trunc p z n)] (r → Trunc p z n)) :
    (LinearMap.range f).FG := Submodule.fg_range f

/-- If the zero residues are already killed, only the actual images of
the lifted matrix need be checked. -/
theorem lift_range_le (M : Matrix r s (prism p).A)
    (T : Submodule (prism p).A (r → (prism p).A))
    (ht : LinearMap.ker (red p z n r) ≤ T) :
    liftU (LinearMap.range (redMatrix p z n M)) ≤ T ↔ ∀ w, M.mulVec w ∈ T := by
  constructor
  · intro h w
    apply h
    rw [lift_iff,red_mulVec]
    exact LinearMap.mem_range_self _ _
  · intro h x hx
    obtain ⟨y,hy⟩ := (lift_iff x).mp hx
    obtain ⟨w,rfl⟩ := red_onto y
    have hd : x - M.mulVec w ∈ LinearMap.ker (red p z n r) := by
      rw [LinearMap.mem_ker,map_sub,red_mulVec,hy,sub_self]
    exact sub_add_cancel x (M.mulVec w) ▸ T.add_mem (ht hd) (h w)

end
end Erdos366.Drop
