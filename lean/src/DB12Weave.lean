import DB12Exact

namespace Erdos366.CommonCuts
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open Real

variable {α : Type} {lo w : α → ℝ} {d : ℝ → ℝ} {u z R : ℝ} {cs : List ℝ}

/-- A pattern-free tail consists only of consecutive filler pieces. -/
theorem tail_only (ord : (u::cs).Pairwise (· < ·))
    (move : ∀ v, u ≤ v → d v = v+z) :
    FitsOrder lo w d [] (pieces R u cs) (u+z) (R+z) := by
  induction cs generalizing u with
  | nil =>
    rw [pieces]
    apply take_filler (u,R) (move u le_rfl)
    exact ⟨[],List.Perm.refl _,show R+z = u+z+(R-u) by ring⟩
  | cons v vs ih =>
    obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
    have uv := lt v List.mem_cons_self
    rw [pieces]
    apply take_filler (u,v) (move u le_rfl)
    rw [show u+z+span (u,v) = v+z by change u+z+(v-u) = v+z; ring]
    exact ih sorted (fun t ht => move t (uv.le.trans ht))

/-- Merge with any increasing refinement containing all remaining
compressed positions. At equality take a pattern entry and keep the
cut. Otherwise take one filler and keep the pattern entry. -/
theorem weave {P : List α} (h : Apart lo w (u+z) P)
    (ord : (u::cs).Pairwise (· < ·))
    (inc : ∀ a ∈ skips lo w z P, a ∈ u::cs)
    (move : ∀ v, u ≤ v → d v = dest lo w z P v) :
    FitsOrder lo w d P (pieces R u cs) (u+z) (R+z+total w P) := by
  induction P generalizing u z cs with
  | nil =>
    rw [show total w [] = 0 by rfl,add_zero]
    exact tail_only ord move
  | cons r rs ih =>
    induction cs generalizing u with
    | nil =>
      have x := inc (lo r-z) (by rw [skips];exact List.mem_cons_self)
      have eq := List.mem_singleton.mp x
      have a : lo r = u+z := by linarith only [eq]
      apply take_pattern r a
      rw [show u+z+w r = u+(z+w r) by ring,
        show R+z+total w (r::rs) = R+(z+w r)+total w rs by
          rw [total,List.map_cons,List.sum_cons,total];ring]
      exact ih (u:=u) (z:=z+w r) (by rw [show u+(z+w r) = lo r+w r by linarith only [a]];exact h.2)
        ord (fun b hb => inc b (by rw [skips];exact List.mem_cons_of_mem _ hb))
        (fun t ht => by rw [move t ht,dest,ite_eq_left (eq.le.trans ht)])
    | cons v vs more =>
      by_cases hit : lo r-z = u
      · have a : lo r = u+z := by linarith only [hit]
        apply take_pattern r a
        rw [show R+z+total w (r::rs) = R+(z+w r)+total w rs by
              rw [total,List.map_cons,List.sum_cons,total];ring,
            show u+z+w r = u+(z+w r) by ring]
        exact ih (u:=u) (z:=z+w r)
          (by rw [show u+(z+w r) = lo r+w r by linarith only [a]];exact h.2)
          ord (fun b hb => inc b (by rw [skips];exact List.mem_cons_of_mem _ hb))
          (fun t ht => by rw [move t ht,dest,ite_eq_left (hit.le.trans ht)])
      · obtain ⟨lt,sorted⟩ := List.pairwise_cons.mp ord
        have uv := lt v List.mem_cons_self
        have later : ∀ a ∈ skips lo w z (r::rs), a ∈ v::vs := by
          intro a ha
          have base : Apart lo w (lo r) (r::rs) := ⟨le_rfl,h.2⟩
          have ha' := skips_low base z a ha
          exact (List.mem_cons.mp (inc a ha)).resolve_left (by
            intro e
            exact hit (by linarith only [h.1,e,ha']))
        have here := later (lo r-z) (by rw [skips];exact List.mem_cons_self)
        have next : v ≤ lo r-z := by
          rcases List.mem_cons.mp here with eq|m
          · exact eq.ge
          · exact ((List.pairwise_cons.mp sorted).1 _ m).le
        rw [pieces]
        apply take_filler (u,v)
        · change d u = u+z
          rw [move u le_rfl,dest,ite_eq_right (not_le.mpr (uv.trans_le next))]
        · rw [show u+z+span (u,v) = v+z by change u+z+(v-u)=v+z;ring]
          exact more ⟨by linarith only [next],h.2⟩ sorted later
            (fun t ht => move t (uv.le.trans ht))

end
end Erdos366.CommonCuts
