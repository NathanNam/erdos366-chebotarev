import JetBranchesDefs

/-! The flattened kernel at an intermediate branch consists of the old
kernel and the vanishing conditions at the preceding branches. -/
namespace Global366.Jet
open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Jets SymStep Change Finset
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1700000
variable {p : Nat.Primes} {m e : ℕ} {ι : Type} {F : Fontaine p} {S : Type} [CommRing S]
variable {H : Frame F S e} {B : Rows F ι m} (C : Extension H B)
variable [DecidableEq ι]

theorem flatList_count (L : List ι) (r : ι × Fin e) :
    (flatList e L).count r = L.count r.1 := by
  rcases r with ⟨j,g⟩
  induction L with
  | nil => simp [flatList]
  | cons i L ih =>
    unfold flatList at ih ⊢
    rw [List.flatMap_cons,List.count_append,ih]
    by_cases h : i = j
    · subst i
      have hf : Function.Injective (fun l : Fin e => (j,l)) :=
        fun _ _ h => (Prod.mk.inj h).2
      rw [List.count_map_of_injective (List.finRange e) _ hf g,List.count_finRange]
      simp [add_comm]
    · have hmem : (j,g) ∉ (List.finRange e).map (fun l => (i,l)) := by simp [h]
      rw [List.count_eq_zero_of_not_mem hmem]
      simp [h]

theorem branchCount_inc (k : ι → ℕ) (i : ι) (g : Fin e) :
    Rows.inc (branchCount k i g.val) (i,g) = branchCount k i (g.val+1) := by
  funext j
  rcases j with ⟨l,r⟩
  by_cases hl : l = i
  · subst l
    simp only [Rows.inc,branchCount,Prod.mk.injEq,Fin.ext_iff,eq_self,true_and]
    split_ifs <;> omega
  · simp [Rows.inc,branchCount,hl]

theorem branch_ker (k : ι → ℕ) (i : ι) (g : Fin e) (u : Fin m → S) :
    (∀ j : ι × Fin e, (H.branch (B.slot j.1) j.2).ξ ^ branchCount k i g.val j ∣
      Change.dot (C.row j.1 j.2) u) ↔
      C.ker k u ∧ ∀ l, l < g → C.read i (k i) u l = 0 := by
  have step (h : C.ker k u) (l : Fin e) :
      C.read i (k i) u l = 0 ↔
      (H.branch (B.slot i) l).ξ^(k i+1) ∣ Change.dot (C.row i l) u := by
    rw [Extension.read,Change.output,(H.branch (B.slot i) l).next_iff (k i)
      (divided _ _ (h i l)),div_eq_zero_iff]
    exact or_iff_left (C.hn i l)
  constructor
  · intro h
    have hu : C.ker k u := fun j l =>
      (pow_dvd_pow _ (Nat.le_add_right _ _)).trans (h (j,l))
    refine ⟨hu,fun l hl => (step hu l).mpr ?_⟩
    simpa only [branchCount,eq_self,true_and,ite_true,
      show l.val < g.val from hl] using h (i,l)
  · rintro ⟨hu,hg⟩ ⟨j,l⟩
    simp only [branchCount]
    split
    · rename_i hj
      rcases hj with ⟨rfl,hl⟩
      exact (step hu l).mp (hg l hl)
    · exact hu j l

theorem flatValues_eq (k : ι → ℕ) (i : ι) (g : Fin e) :
    flatValues C (branchCount k i g.val) (i,g) = C.values k i g := by
  have eq : branchCount k i g.val (i,g) = k i := by simp [branchCount]
  ext x
  simp only [flatValues,Extension.values,Set.mem_ofPred_eq,eq,branch_ker,and_assoc]

end
end Global366.Jet
#print axioms Global366.Jet.flatList_count
#print axioms Global366.Jet.branchCount_inc
#print axioms Global366.Jet.branch_ker
#print axioms Global366.Jet.flatValues_eq
