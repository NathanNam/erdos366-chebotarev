import JetBranchesStep
/-! The grouped extension walk agrees with the sequential walk on single branches. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)
variable [DecidableEq ι]

def branchValue (k : ι → ℕ) (i : ι) (t : ℕ) : ℝ :=
  if h : t < e then sInf (C.values k i ⟨t,h⟩) else 0

theorem flat_prefix (k : ι → ℕ) (i : ι)
    (h : ∀ g, IsLeast (C.values k i g) (sInf (C.values k i g)))
    (t : ℕ) (ht : t ≤ e) (T : List (ι × Fin e))
    (ha : FlatAttained C (branchCount k i t) T) :
    let W := (((List.finRange e).take t).map (fun g => (i,g))) ++ T
    flatCost C (fun r => k r.1) W =
        B.discount i * (∑ l ∈ range t, branchValue C k i l) + flatCost C (branchCount k i t) T ∧
      FlatAttained C (fun r => k r.1) W := by
  induction t generalizing T with
  | zero =>
    have hk : branchCount (e:=e) k i 0 = fun r => k r.1 := by funext j; simp [branchCount]
    rw [hk] at ha
    simp [hk,ha]
  | succ t ih =>
    let g : Fin e := ⟨t,by omega⟩
    have hinc : Rows.inc (branchCount k i t) (i,g) = branchCount k i (t+1) :=
      branchCount_inc k i g
    have heq : flatValues C (branchCount k i t) (i,g) = C.values k i g :=
      flatValues_eq C k i g
    have hT : FlatAttained C (branchCount k i t) ((i,g)::T) := by
      rw [FlatAttained,heq,hinc]
      exact ⟨h g,ha⟩
    have hw : (List.finRange e).take (t+1) = (List.finRange e).take t ++ [g] := by
      rw [List.take_succ_eq_append_getElem (show t < (List.finRange e).length by
        rw [List.length_finRange]
        exact g.isLt),List.getElem_finRange]
      rfl
    have hval : branchValue C k i t = sInf (C.values k i g) := dite_eq_left g.isLt
    obtain ⟨hc,ha'⟩ := ih (by omega) ((i,g)::T) hT
    dsimp only
    rw [hw,List.map_append,List.append_assoc,List.map_singleton,List.singleton_append]
    refine ⟨?_,ha'⟩
    rw [hc,flatCost,heq,hinc,sum_range_succ,hval,mul_add,add_assoc]

theorem flat_walk (k : ι → ℕ) (L : List ι) (h : C.Attained k L) :
    flatCost C (fun r => k r.1) (flatList e L) = C.cost k L ∧
      FlatAttained C (fun r => k r.1) (flatList e L) := by
  induction L generalizing k with
  | nil => simp [flatList,flatCost,FlatAttained,Extension.cost]
  | cons i L ih =>
    rw [Extension.Attained] at h
    obtain ⟨hc,ha⟩ := ih (Rows.inc k i) h.2.2
    have hend : branchCount (e:=e) k i e = fun r => Rows.inc k i r.1 := by
      funext r
      simp [branchCount,Rows.inc,r.2.isLt]
    have htail : FlatAttained C (branchCount k i e) (flatList e L) := by rw [hend]; exact ha
    have hw := flat_prefix C k i h.2.1 e le_rfl (flatList e L) htail
    have hsum : (∑ l ∈ range e, branchValue C k i l) = ∑ g, sInf (C.values k i g) := by
      rw [← Fin.sum_univ_eq_sum_range (branchValue C k i)]
      exact sum_congr rfl (fun g _ => dite_eq_left g.isLt)
    have ht : (List.finRange e).take e = List.finRange e := List.take_of_length_le (by simp)
    dsimp only at hw
    rw [ht,hend,hc,hsum] at hw
    rw [Extension.cost,flatList,List.flatMap_cons]
    exact hw

end
end Global366.Jet

#print axioms Global366.Jet.flat_prefix
#print axioms Global366.Jet.flat_walk
