import ClassLattice
import CubeResidue

namespace Class366
set_option autoImplicit false
set_option maxHeartbeats 1500000

theorem class_avoid {n h : ℕ} (he : n=3*h^2) (hg : Nat.Full 3 (n+1)) :
    ¬2 ∣ n+1 ∧ ¬3 ∣ n+1 ∧ ¬17 ∣ n+1 := by
  refine ⟨?_,by omega,?_⟩
  · intro hd
    have k : 8 ∣ n+1 := hg 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two,hd,by omega⟩)
    have p : (n:ℤ)=3*(h:ℤ)^2 := by exact_mod_cast he
    have q : (8:ℤ) ∣ (n:ℤ)+1 := by exact_mod_cast k
    have r := sq_mod (h:ℤ)
    omega
  · have t : ∀ j : Fin 17, (3*j.val^2+1)%17 ≠ 0 := by decide
    have u := t ⟨h%17,Nat.mod_lt _ (by decide)⟩
    change (3*(h%17)^2+1)%17 ≠ 0 at u
    rw [he,Nat.dvd_iff_mod_eq_zero]
    rw [Nat.add_mod,Nat.mul_mod,Nat.pow_mod]
    rw [Nat.add_mod,Nat.mul_mod] at u
    exact u

theorem class_min_base {v : ℕ} (hv : 0<v) (lim : v<19)
    (h2 : ¬2 ∣ v) (h3 : ¬3 ∣ v) (h17 : ¬17 ∣ v) :
    v=1 ∨ v=5 ∨ v=7 ∨ v=11 ∨ v=13 := by
  have t : ∀ j : Fin 19, 0<j.val → ¬2 ∣ j.val → ¬3 ∣ j.val → ¬17 ∣ j.val →
      j.val=1 ∨ j.val=5 ∨ j.val=7 ∨ j.val=11 ∨ j.val=13 := by decide
  exact t ⟨v,lim⟩ hv h2 h3 h17

theorem class_min_pair {y z : ℕ} (hy : y=1 ∨ y=5 ∨ y=7 ∨ y=11 ∨ y=13)
    (hz : z=1 ∨ z=5 ∨ z=7 ∨ z=11 ∨ z=13)
    (lim : y*z < 19)
    (h : (1*(y^4*z^5%9))%9=1 ∨ (8*(y^4*z^5%9))%9=1) :
    y=1 ∧ z=1 := by
  revert lim h
  rcases hy with rfl|rfl|rfl|rfl|rfl <;> rcases hz with rfl|rfl|rfl|rfl|rfl <;>
    decide

theorem coeff_min {n h x y z : ℕ} (hn : 0<n) (he : n=3*h^2)
    (hf : Nat.Full 2 n) (hg : Nat.Full 3 (n+1)) (hx : 0<x) (hy : 0<y) (hz : 0<z)
    (ha : n+1=x^3*y^4*z^5) : 19 ≤ y*z := by
  by_contra! lim
  obtain ⟨h2,h3,h17⟩ := class_avoid he hg
  have dx : x ∣ n+1 := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_pow_self x (by decide : 3 ≠ 0)) _) _
  have dy : y ∣ n+1 := by
    rw [ha]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self y (by decide : 4 ≠ 0)) _) _
  have dz : z ∣ n+1 := by
    rw [ha]
    exact dvd_mul_of_dvd_right (dvd_pow_self z (by decide : 5 ≠ 0)) _
  have c : x.Coprime 6 := by
    have p := Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ x from fun k => h2 (k.trans dx))
    have q := Nat.prime_three.coprime_iff_not_dvd.mpr (show ¬3 ∣ x from fun k => h3 (k.trans dx))
    exact (p.mul_left q).symm
  have y0 := class_min_base hy ((Nat.le_mul_of_pos_right y hz).trans_lt lim)
    (fun k => h2 (k.trans dy)) (fun k => h3 (k.trans dy)) (fun k => h17 (k.trans dy))
  have z0 := class_min_base hz ((Nat.le_mul_of_pos_left z hy).trans_lt lim)
    (fun k => h2 (k.trans dz)) (fun k => h3 (k.trans dz)) (fun k => h17 (k.trans dz))
  have h9 := CubeTail366.three_powerful hn hf (by omega)
  have hm : (n+1)%9=1 := by omega
  rw [ha,mul_assoc,Nat.mul_mod] at hm
  obtain ⟨rfl,rfl⟩ := class_min_pair y0 z0 lim (by
    rcases CubeTail366.cube_mod_nine c with e|e
    · exact .inl (by rwa [e] at hm)
    · exact .inr (by rwa [e] at hm))
  simp only [one_pow,mul_one] at ha
  have hu : 1<x := by
    by_contra! le
    rw [show x=1 by omega,one_pow] at ha
    omega
  apply no_cube (u:=(x:ℤ)) (h:=(h:ℤ)) (by exact_mod_cast hu)
  exact_mod_cast (show 1+3*h^2=x^3 by omega)

end Class366
#print axioms Class366.class_avoid
#print axioms Class366.class_min_base
#print axioms Class366.class_min_pair
#print axioms Class366.coeff_min
