import DC12Catalog

namespace Erdos366.GroupOrder
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

open scoped Classical
variable {ι : Type} {J : List ι} {i j : ι} {f u : ι → ℕ} {e k n q r : ℕ}

def stride (J : List ι) (e : ℕ) := space J (fun _ => e)

def later (J : List ι) (e : ℕ) (i : ι) (q : ℕ) :=
  pack (stride J e) (q/e) (addr J (fun _ => e) i (q%e))

theorem later_iff (hi : i ∈ J) (he : 0 < e) :
    later J e i q < n*stride J e ↔ q < n*e := by
  have h : addr J (fun _ => e) i (q%e) < stride J e :=
    addr_lt hi (Nat.mod_lt q he)
  rw [later,pack_iff h,Nat.div_lt_iff_lt_mul he]

theorem later_eq (hi : i ∈ J) (hj : j ∈ J) (he : 0 < e)
    (eq : later J e i q = later J e j r) : i = j ∧ q = r := by
  have a : addr J (fun _ => e) i (q%e) < stride J e := addr_lt hi (Nat.mod_lt q he)
  have b : addr J (fun _ => e) j (r%e) < stride J e := addr_lt hj (Nat.mod_lt r he)
  obtain ⟨hd,ht⟩ := pack_eq a b eq
  obtain ⟨x,y⟩ := addr_eq hi hj (Nat.mod_lt _ he) (Nat.mod_lt _ he) ht
  have h := Nat.mod_add_div q e
  rw [hd,y,Nat.mod_add_div] at h
  exact ⟨x,h.symm⟩

theorem later_run (J : List ι) (i : ι) (g : ℕ) (hr : r < e) :
    later J e i (g*e+r) = g*stride J e + offset (fun _ => e) i J + r := by
  change later J e i (pack e g r) = _
  rw [later,pack_div hr,pack_mod hr,pack,addr,add_assoc]

end
end Erdos366.GroupOrder
