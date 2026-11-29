import OMAStatements.S_oeis_a294475
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.Tactic
open PowerSeries
namespace A294475
private theorem balance (G : PowerSeries ℤ) (s m : ℕ) :
    coeff (s+1) (G^m) * (s+1 : ℤ) = (m : ℤ) * coeff s (G^(m-1) * derivative ℤ G) := by
  have h := congrArg (coeff (R := ℤ) s) (derivative_pow G m)
  rw [coeff_derivative, mul_assoc] at h
  rw [← nsmul_eq_mul, map_nsmul] at h
  simpa [nsmul_eq_mul] using h
private abbrev B := ZMod 2
private abbrev P := PowerSeries B
private noncomputable abbrev red := PowerSeries.map (Int.castRingHom B)
private theorem sq (H : P) : expand 2 (by decide) H = H^2 := by
  have h := MvPowerSeries.map_frobenius_expand (R := B) 2 (by decide) (f := H)
  have hf : frobenius B 2 = RingHom.id B := Subsingleton.elim _ _
  rw [hf, MvPowerSeries.map_id] at h
  exact h
private theorem red_eq (F : PowerSeries ℤ) (h : F = subst (X^2) F + X*subst (X^4) F) :
    red F = red F^2 + X * red F^4 := by
  rw [← expand_apply 2 (by decide), ← expand_apply 4 (by decide)] at h
  have hh := congrArg red h
  have e (f : P) : expand 4 (by decide) f = f^4 := by
    rw [expand_mul 2 (by decide) 2 (by decide), sq, sq, ← pow_mul]
  simpa [red, map_expand, sq, e] using hh
private theorem evenpower (G : PowerSeries ℤ) (s b : ℕ) :
    coeff (s+1) (red G ^ (2*(s+1)*b)) = 0 := by
  have h := balance G s (2*(s+1)*b)
  push_cast at h
  have hz : coeff (s+1) (G^(2*(s+1)*b)) = 2*b * coeff s (G^(2*(s+1)*b-1)*derivative ℤ G) := by
    apply mul_right_cancel₀ (b := (s:ℤ)+1) (by positivity)
    linear_combination h
  rw [← map_pow, coeff_map, hz]
  simp [show (2:B)=0 by decide]
private theorem parity (G : PowerSeries ℤ) (F : P) (h : red G = 1+X*F^2)
    (s b : ℕ) (hs : Even (s+1)) :
    coeff (s+1) (red G^(2*(s+1)*b+1)) = 0 := by
  let H := red G ^ ((s+1)*b)
  have hh : red G^(2*(s+1)*b) = H^2 := by simp [H, ← pow_mul]; ring_nf
  have he : red G^(2*(s+1)*b+1) = red G^(2*(s+1)*b) + X*(H*F)^2 := by
    calc
      _ = red G^(2*(s+1)*b) * (1+X*F^2) := congrArg (_ * ·) h
      _ = _ := by rw [hh]; ring
  rw [he, map_add, evenpower, zero_add, mul_comm X, coeff_succ_mul_X, ← sq]
  apply coeff_expand_of_not_dvd
  obtain ⟨a, ha⟩ := hs
  omega
private theorem invform (A C : P) (u : A*C=1) (e : A=A^2+X*A^4) : C=1+X*A^2 := by
  calc
    C = (A*C)*C := by rw [u, one_mul]
    _ = (A^2+X*A^4)*C^2 := by rw [← e]; ring
    _ = (A*C)^2 + X*A^2*(A*C)^2 := by ring
    _ = _ := by rw [u]; ring
private theorem dmap (G : PowerSeries ℤ) : red (derivative ℤ G) = derivative B (red G) := by
  ext s
  simp [red, coeff_map, coeff_derivative]
private theorem dform (F : P) : derivative B (1+X*F^2 : P) = F^2 := by
  have hz : (2:P) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg (C (R := B)) (show (2:B)=0 by decide)
  simp [Derivation.leibniz, smul_eq_mul, hz]
theorem solution (F : PowerSeries ℤ) (h₀ : constantCoeff F = 1)
    (hf : F = subst (X^2) F + X*subst (X^4) F) (n : ℕ) (hn : 2 ≤ n) :
    ∃ k : ℤ, (-1:ℤ)^n * coeff n ((Ring.inverse F)^((n+1)^2)) = 2*((n:ℤ)+1)^2*k := by
  let G := Ring.inverse F
  have hu : IsUnit F := isUnit_iff_constantCoeff.mpr (by simp [h₀])
  have u : F*G = 1 := Ring.mul_inverse_cancel _ hu
  have ub : red F * red G = 1 := by simpa using congrArg red u
  have hg := invform _ _ ub (red_eq _ hf)
  obtain ⟨s, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (n := n) (by omega)
  let n := s+1
  let m := (n+1)^2
  let c := coeff n (G^m)
  let d := coeff s (G^(m-1)*derivative ℤ G)
  have h : c*(n:ℤ)=(m:ℤ)*d := by simpa [c,d,n] using balance G s m
  let q := ((n:ℤ)+2)*d*(-1)+c
  have hq : c=(m:ℤ)*q := by
    dsimp [q,m] at *; push_cast at *; linear_combination -((n:ℤ)+2)*h
  have hd : d=q*n := by
    apply mul_left_cancel₀ (a := (m:ℤ)) (by dsimp [m]; positivity)
    rw [← h, ← mul_assoc, ← hq]
  have z : (q:B)=0 := by
    rcases Nat.even_or_odd n with he | ho
    · obtain ⟨a,ha⟩ := he
      have E : m=2*(s+1)*(a+1)+1 := by dsimp [m]; change (n+1)^2=2*n*(a+1)+1; rw [ha]; ring
      have hc : (c:B)=0 := by
        have := parity G (red F) hg s (a+1) ⟨a,ha⟩
        rw [← map_pow, coeff_map] at this
        simpa [c,E,n] using this
      rw [hq] at hc
      simpa [m,ha, ← two_mul, show (2:B)=0 by decide] using hc
    · obtain ⟨a,ha⟩ := ho
      have hsa : s = 2*a := by dsimp [n] at ha; omega
      obtain ⟨v,hv⟩ := Nat.exists_eq_succ_of_ne_zero (n := s) (by omega)
      have E : m-1=(2*(v+1)*(a+2)+1)+2 := by dsimp [m,n]; change s = v+1 at hv; rw [← hv,hsa]; exact Nat.sub_eq_of_eq_add (by ring)
      have hz := parity G (red F) hg v (a+2) (show Even (v+1) from ⟨a,by omega⟩)
      have dd : red (G^(m-1)*derivative ℤ G) = red G^(2*(v+1)*(a+2)+1) := by
        rw [map_mul, map_pow, dmap, show derivative B (red G) = red F^2 by rw [hg,dform], E, pow_add]
        calc
          _ = red G^(2*(v+1)*(a+2)+1)*(red F*red G)^2 := by ring
          _ = _ := by rw [ub]; ring
      have db := congrArg (coeff s) dd
      rw [hv] at db
      rw [hz] at db
      have dz : (d:B)=0 := by
        rw [coeff_map] at db
        simpa only [d,hv,Int.coe_castRingHom] using db
      rw [hd] at dz
      simpa [ha, show (2:B)=0 by decide] using dz
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd q 2).mp z
  refine ⟨(-1:ℤ)^n*k, ?_⟩
  change (-1:ℤ)^n*c = 2*((n:ℤ)+1)^2*((-1:ℤ)^n*k)
  rw [hq,hk]; dsimp [m]; ring
end A294475

-- Statement by @menelikbaye-digitalmethod; problem: OEIS A294475.
theorem OMA.solution : type_of% @OMA.S_oeis_a294475.main := A294475.solution
