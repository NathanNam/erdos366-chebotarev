import BU78Finish

namespace Erdos366.BillGate
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
open Erdos366.QuotientTerm Erdos366.SameGate Erdos366.RawPacket Erdos366.ShadowAngles
open scoped Classical
variable {β : Type} {s : Finset β} {W : β → ℕ} {D : ℕ}

/-- A nonfinal forest has two roots of the same minimum weight. -/
theorem partner (total : ∑ i ∈ s, (2:ℕ) ^ W i = 2 ^ D) {i : β} (hi : i ∈ s)
    (low : ∀ j ∈ s, W i ≤ W j) (others : (s.erase i).Nonempty) :
    ∃ j ∈ s.erase i, W j = W i := by
  have split := s.sum_erase_add (fun j => (2:ℕ) ^ W j) hi
  change (∑ j ∈ s.erase i, (2:ℕ) ^ W j) + 2 ^ W i = _ at split
  rw [total] at split
  have pos : 0 < ∑ j ∈ s.erase i, (2:ℕ) ^ W j :=
    Finset.sum_pos (fun j _ => Nat.two_pow_pos (W j)) others
  have lt : W i < D := (Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mp (by omega)
  by_contra! bad
  have he : (2:ℕ) ^ (W i+1) ∣ ∑ j ∈ s.erase i, (2:ℕ) ^ W j := by
    apply Finset.dvd_sum
    intro j hj
    exact pow_dvd_pow _ (lt_of_le_of_ne (low j (Finset.mem_erase.mp hj).2) (bad j hj).symm)
  have hh : (2:ℕ) ^ (W i+1) ∣ 2 ^ W i := by
    have hm := Nat.dvd_sub (pow_dvd_pow (2:ℕ) lt) he
    rwa [← split,Nat.add_sub_cancel_left] at hm
  exact (not_le.mpr ((Nat.pow_lt_pow_iff_right (by decide : 1 < (2:ℕ))).mpr
    (Nat.lt_succ_self (W i)))) (Nat.le_of_dvd (Nat.two_pow_pos _) hh)

/-- Remove j and raise the exponent at i by one. -/
theorem weight (total : ∑ i ∈ s, (2:ℕ) ^ W i = 2 ^ D) {i j : β}
    (hi : i ∈ s) (hj : j ∈ s.erase i) (eq : W j = W i) :
    ∑ k ∈ s.erase j, (2:ℕ) ^ (if k = i then W i + 1 else W k) = 2 ^ D := by
  have hi' : i ∈ s.erase j := Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1.symm,hi⟩
  rw [← Finset.sum_erase_add _ _ hi']
  have aux : (∑ k ∈ (s.erase j).erase i, (2:ℕ) ^ (if k = i then W i+1 else W k)) =
      ∑ k ∈ (s.erase j).erase i, (2:ℕ) ^ W k := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [ite_eq_right (Finset.mem_erase.mp hk).1]
  rw [aux,ite_eq_left rfl,pow_succ]
  have h := s.sum_erase_add (fun k => (2:ℕ) ^ W k) (Finset.mem_erase.mp hj).2
  rw [← Finset.sum_erase_add _ _ hi',eq,total] at h
  omega

/-- Maintain one subtree per active representative. Each original label has a
unique active home and its depth already realized inside that home is tracked. -/
theorem forest (f : β → ℕ) (D : ℕ) (s : Finset β) (W : β → ℕ) (F : β → Tree β Unit)
    (total : ∑ i ∈ s, (2:ℕ) ^ W i = 2 ^ D)
    (sep : ∀ i ∈ s, Separate (F i))
    (apart : ∀ i ∈ s, ∀ j ∈ s, ∀ n, occurs n (F i) → occurs n (F j) → i = j)
    (all : ∀ n, ∃ i ∈ s, occurs n (F i))
    (len : ∀ i ∈ s, ∀ n, occurs n (F i) → level (F i) n + D = f n + W i) :
    ∃ t : Tree β Unit, Separate t ∧ (∀ n, occurs n t) ∧ ∀ n, level t n = f n := by
  induction s using Finset.strongInductionOn generalizing W F with
  | _ s ih =>
    have ne : s.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h,Finset.sum_empty] at total
      exact (Nat.two_pow_pos D).ne' total.symm
    obtain ⟨i,hi,low⟩ := s.exists_min_image W ne
    by_cases rest : (s.erase i).Nonempty
    · obtain ⟨j,hj,eq⟩ := partner total hi low rest
      obtain ⟨hne,hjs⟩ := Finset.mem_erase.mp hj
      have hi' := Finset.mem_erase.mpr ⟨hne.symm,hi⟩
      have hsep : ∀ n, occurs n (F i) → ¬ occurs n (F j) :=
        fun n a b => hne (apart j hjs i hi n b a)
      let u : Tree β Unit := .node ambient () (F i) (F j)
      let F' := fun k => if k = i then u else F k
      refine ih (s.erase j) (Finset.erase_ssubset hjs)
        (fun k => if k = i then W i + 1 else W k) F' (weight total hi hj eq) ?_ ?_ ?_ ?_
      · intro k hk
        by_cases hit : k=i
        · rw [hit,show F' i = u from ite_eq_left rfl]
          exact ⟨sep i hi,sep j hjs,hsep⟩
        · rw [show F' k = F k from ite_eq_right hit]
          exact sep k (Finset.mem_erase.mp hk).2
      · have back : ∀ k ∈ s.erase j, ∀ n, occurs n (F' k) →
            ∃ a ∈ s, occurs n (F a) ∧ k = (if a = j then i else a) := by
          intro k hk n occ
          by_cases hit : k=i
          · subst k
            rw [show F' i = u from ite_eq_left rfl] at occ
            rcases (show occurs n (F i) ∨ occurs n (F j) from occ) with x|y
            · exact ⟨i,hi,x,(ite_eq_right hne.symm).symm⟩
            · exact ⟨j,hjs,y,(ite_eq_left rfl).symm⟩
          · rw [show F' k = F k from ite_eq_right hit] at occ
            exact ⟨k,(Finset.mem_erase.mp hk).2,occ,(ite_eq_right (Finset.mem_erase.mp hk).1).symm⟩
        intro k hk l hl n x y
        obtain ⟨a,ha,xa,ea⟩ := back k hk n x
        obtain ⟨b,hb,xb,eb⟩ := back l hl n y
        rw [ea,eb,apart a ha b hb n xa xb]
      · intro n
        obtain ⟨k,hk,occ⟩ := all n
        by_cases hit : k=i
        · subst k
          exact ⟨i,hi',by rw [show F' i = u from ite_eq_left rfl]; exact Or.inl occ⟩
        by_cases hit' : k=j
        · subst k
          exact ⟨i,hi',by rw [show F' i = u from ite_eq_left rfl]; exact Or.inr occ⟩
        exact ⟨k,Finset.mem_erase.mpr ⟨hit',hk⟩,by rw [show F' k = F k from ite_eq_right hit];exact occ⟩
      · intro k hk n occ
        by_cases hit : k=i
        · subst k
          rw [show F' i = u from ite_eq_left rfl] at occ ⊢
          rw [ite_eq_left rfl]
          change (if occurs n (F i) then level (F i) n else level (F j) n) + 1 + D = _
          rcases (show occurs n (F i) ∨ occurs n (F j) from occ) with x|y
          · rw [ite_eq_left x]
            have := len i hi n x
            omega
          · rw [ite_eq_right (fun x => hsep n x y)]
            have := len j hjs n y
            omega
        · rw [show F' k = F k from ite_eq_right hit] at occ ⊢
          rw [ite_eq_right hit]
          exact len k (Finset.mem_erase.mp hk).2 n occ
    · have sing : s = {i} :=
        ((Finset.erase_eq_empty_iff s i).mp (Finset.not_nonempty_iff_eq_empty.mp rest)).resolve_left ne.ne_empty
      rw [sing,Finset.sum_singleton] at total
      have eq := (Nat.pow_right_inj (by decide : 1 < (2:ℕ))).mp total
      have cover : ∀ n, occurs n (F i) := by
        intro n
        obtain ⟨k,hk,occ⟩ := all n
        rw [sing,Finset.mem_singleton] at hk
        rwa [← hk]
      refine ⟨F i,sep i hi,cover,fun n => ?_⟩
      have := len i hi n (cover n)
      omega

theorem deepest (t : Tree β Unit) (sep : Separate t) :
    ∃ n, occurs n t ∧ level t n = depth t := by
  induction t with
  | leaf B n => exact ⟨n,rfl,rfl⟩
  | node J m l r il ir =>
    rcases le_total (depth l) (depth r) with h|h
    · obtain ⟨n,hn,hn'⟩ := ir sep.2.1
      refine ⟨n,Or.inr hn,?_⟩
      rw [level,ite_eq_right (fun x => sep.2.2 n x hn),hn',depth,max_eq_right h]
    · obtain ⟨n,hn,hn'⟩ := il sep.1
      refine ⟨n,Or.inl hn,?_⟩
      rw [level,ite_eq_left hn,hn',depth,max_eq_left h]

/-- Spectral 8467–8468 and 8909–8917. Positive depths as in the paper are
allowed. The one-leaf depth-zero case also works. There is one copy of each
label, with the prescribed share, and the denominator used by same_batch
divides every integral multiplier that clears all those shares. -/
theorem prescribed [Fintype β] (f : β → ℕ)
    (total : ∑ n, 1 / (2:ℝ) ^ f n = 1) :
    ∃ t : Tree β Unit, Separate t ∧ (∀ n, occurs n t) ∧ (∀ n, level t n = f n) ∧
      (∀ n, share t n = 1 / (2:ℝ) ^ f n) ∧
      ∀ d : ℕ, (∀ n, ∃ a : ℕ, (1 / (2:ℝ) ^ f n) * d = (a : ℝ)) → denom t ∣ d := by
  let D := Finset.univ.sup f
  have hf : ∀ n, f n ≤ D := fun n => Finset.le_sup (f := f) (Finset.mem_univ n)
  have cleared : (∑ n, (2:ℕ) ^ (D - f n)) = 2 ^ D := by
    suffices h : (∑ n, (2:ℝ) ^ (D - f n)) = 2 ^ D by exact_mod_cast h
    calc
      _ = ∑ n, (1 / (2:ℝ) ^ f n) * 2 ^ D := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [div_mul_eq_mul_div,one_mul,eq_div_iff (by positivity),← pow_add,Nat.sub_add_cancel (hf n)]
      _ = _ := by rw [← Finset.sum_mul,total,one_mul]
  obtain ⟨t,sep,occ,lev⟩ := forest f D Finset.univ (fun n => D - f n)
    (fun n => .leaf ambient n) cleared (fun _ _ => trivial)
    (fun _ _ _ _ _ a b => Eq.trans a (Eq.symm b))
    (fun n => ⟨n,Finset.mem_univ _,rfl⟩)
    (fun i _ n h => by
      change i = n at h
      subst i
      change 0 + D = _
      rw [zero_add,Nat.add_sub_of_le (hf n)])
  refine ⟨t,sep,occ,lev,fun n => by rw [share,lev],?_⟩
  intro d hd
  obtain ⟨n,_,deep⟩ := deepest t sep
  obtain ⟨a,ha⟩ := hd n
  rw [← lev n,deep,div_mul_eq_mul_div,one_mul,div_eq_iff (by positivity),mul_comm] at ha
  exact ⟨a,by unfold denom;exact_mod_cast ha⟩

end
end Erdos366.BillGate
