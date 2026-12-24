import Teorema616CotaW0GZ4C2
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega

namespace MILO.Teorema616Verificado

open CuadradosMagicos3x3.Nivel3

/-- Motor 1: Extracción de raíz cuarta entera:
    gz < 21 * F en general, y mejora exacta gz < 17 * F cuando w0 ≥ 2 (usando 167042 = 2 * 17^4). -/
theorem cota_lineal_gz_y_mejora_17F_616 (F W w0 gz : ℤ)
    (hF : 0 < F) (hw0 : 0 < w0) (hgz : 0 < gz)
    (hF4W : F ^ 4 < W) (hWbound : w0 * gz ^ 4 * W < 167042 * F ^ 8) :
    gz < 21 * F ∧ (2 ≤ w0 → gz < 17 * F) ∧ w0 < 167042 * F ^ 4 := by
  have hmain := cota_w0gz4_por_F4_c2 F W w0 gz hF hw0 hgz hF4W hWbound
  have hgz4_pos : 0 < gz ^ 4 := by positivity
  have hw0_ge1 : 1 ≤ w0 := by omega
  have hgz4_le : gz ^ 4 ≤ w0 * gz ^ 4 := by nlinarith
  have hgz4_lt : gz ^ 4 < (21 * F) ^ 4 := by
    have hF4 : 0 < F ^ 4 := by positivity
    have h21 : (21 * F) ^ 4 = 194481 * F ^ 4 := by ring
    linarith
  have hgz21 : gz < 21 * F := by
    by_contra hge
    have hle : 21 * F ≤ gz := by omega
    have hsq : (21 * F) ^ 2 ≤ gz ^ 2 := by nlinarith
    have hq : (21 * F) ^ 4 ≤ gz ^ 4 := by
      have h1 : 0 ≤ (21 * F) ^ 2 := by positivity
      nlinarith [show (21 * F) ^ 4 = ((21 * F) ^ 2) ^ 2 by ring, show gz ^ 4 = (gz ^ 2) ^ 2 by ring]
    omega
  have hw0_lt : w0 < 167042 * F ^ 4 := by
    have hgz4_ge1 : 1 ≤ gz ^ 4 := by omega
    nlinarith
  refine ⟨hgz21, ?_, hw0_lt⟩
  intro hw2
  have h2gz4 : 2 * gz ^ 4 < 2 * (17 * F) ^ 4 := by
    have h17 : 2 * (17 * F) ^ 4 = 167042 * F ^ 4 := by ring
    nlinarith
  have hgz17_4 : gz ^ 4 < (17 * F) ^ 4 := by omega
  by_contra hge
  have hle : 17 * F ≤ gz := by omega
  have hsq : (17 * F) ^ 2 ≤ gz ^ 2 := by nlinarith
  have hq : (17 * F) ^ 4 ≤ gz ^ 4 := by
    have h1 : 0 ≤ (17 * F) ^ 2 := by positivity
    nlinarith [show (17 * F) ^ 4 = ((17 * F) ^ 2) ^ 2 by ring, show gz ^ 4 = (gz ^ 2) ^ 2 by ring]
  omega

/-- Motor 2: Encapsulamiento bilateral de W y refinamiento por la brecha F^4 + 1 ≤ W
    (en particular w0 * gz^4 ≤ 83520 cuando F = 1). -/
theorem cota_bilateral_W_y_brecha_616 (F W w0 gz : ℤ)
    (hF : 0 < F) (hw0 : 0 < w0) (hgz : 0 < gz)
    (hF4W : F ^ 4 < W) (hWbound : w0 * gz ^ 4 * W < 167042 * F ^ 8) :
    F ^ 4 + 1 ≤ W ∧
    W < 167042 * F ^ 8 ∧
    w0 * gz ^ 4 * (F ^ 4 + 1) < 167042 * F ^ 8 ∧
    (F = 1 → w0 * gz ^ 4 ≤ 83520) := by
  have hWge : F ^ 4 + 1 ≤ W := by omega
  have hwgz_pos : 0 < w0 * gz ^ 4 := by positivity
  have hwgz_ge1 : 1 ≤ w0 * gz ^ 4 := by omega
  have hF4 : 0 < F ^ 4 := by positivity
  have hWpos : 0 < W := by omega
  have hWlt : W < 167042 * F ^ 8 := by nlinarith
  have hbrecha : w0 * gz ^ 4 * (F ^ 4 + 1) < 167042 * F ^ 8 := by
    have hle : w0 * gz ^ 4 * (F ^ 4 + 1) ≤ w0 * gz ^ 4 * W :=
      mul_le_mul_of_nonneg_left hWge (le_of_lt hwgz_pos)
    linarith
  refine ⟨hWge, hWlt, hbrecha, ?_⟩
  intro hF1
  rw [hF1] at hbrecha
  omega

/-- Motor 3: Generalización paramétrica a cualquier constante C y cualquier exponente k ∈ ℕ. -/
theorem generalizacion_constante_exponente_616 (F W A C : ℤ) (k : ℕ)
    (hF : 0 < F) (hA : 0 < A) (hFkW : F ^ k < W) (hbound : A * W < C * F ^ (2 * k)) :
    A < C * F ^ k ∧ 0 < C := by
  have hFk_pos : 0 < F ^ k := by positivity
  have h1 : A * F ^ k < A * W := mul_lt_mul_of_pos_left hFkW hA
  have h2 : F ^ k * A < F ^ k * (C * F ^ k) := by
    have hr1 : F ^ k * A = A * F ^ k := by ring
    have hr2 : F ^ k * (C * F ^ k) = C * F ^ (2 * k) := by
      rw [show 2 * k = k + k by omega, pow_add]
      ring
    linarith only [h1, hbound, hr1, hr2]
  have hlt : A < C * F ^ k := lt_of_mul_lt_mul_left h2 (le_of_lt hFk_pos)
  have hC : 0 < C := by
    by_contra hle
    have hC0 : C ≤ 0 := by omega
    have hprod : C * F ^ k ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hC0 (le_of_lt hFk_pos)
    omega
  exact ⟨hlt, hC⟩

/-- Motor 4: Estructura exacta de la constante 167042 = 2 * 17^4 = 2 * 289^2 y acotación de raíz cuarta. -/
theorem estructura_constante_167042_616 :
    (167042 : ℤ) = 2 * 17 ^ 4 ∧
    (167042 : ℤ) = 2 * 289 ^ 2 ∧
    (20 : ℤ) ^ 4 < 167042 ∧
    (167042 : ℤ) < 21 ^ 4 ∧
    (∀ F : ℤ, 167042 * F ^ 4 = 2 * (17 * F) ^ 4) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro F
  ring

/-- Motor 5: Testigo admisible en F = 1 y necesidad estricta de F^4 < W. -/
theorem testigos_y_necesidad_616 :
    ((1 : ℤ) ^ 4 < 2 ∧ 1 * (16 : ℤ) ^ 4 * 2 < 167042 * 1 ^ 8 ∧ 1 * (16 : ℤ) ^ 4 < 167042 * 1 ^ 4) ∧
    (167042 * (2 : ℤ) ^ 4 * 1 < 167042 * 2 ^ 8 ∧ ¬ (167042 * (2 : ℤ) ^ 4 < 167042 * 2 ^ 4)) := by
  refine ⟨by norm_num, by norm_num⟩

/-- Teorema Maestro del paquete 104 (Teorema #616 de MILO). -/
theorem teorema_616_maestro :
    (∀ F W w0 gz : ℤ, 0 < F → 0 < w0 → 0 < gz → F ^ 4 < W →
      w0 * gz ^ 4 * W < 167042 * F ^ 8 →
      w0 * gz ^ 4 < 167042 * F ^ 4 ∧ gz < 21 * F ∧ (2 ≤ w0 → gz < 17 * F)) ∧
    ((167042 : ℤ) = 2 * 17 ^ 4) ∧
    (∀ F W A C : ℤ, ∀ k : ℕ, 0 < F → 0 < A → F ^ k < W → A * W < C * F ^ (2 * k) → A < C * F ^ k) := by
  refine ⟨?_, by norm_num, fun F W A C k hF hA hFkW hb => (generalizacion_constante_exponente_616 F W A C k hF hA hFkW hb).1⟩
  intro F W w0 gz hF hw0 hgz hF4W hWbound
  have hc := cota_lineal_gz_y_mejora_17F_616 F W w0 gz hF hw0 hgz hF4W hWbound
  exact ⟨cota_w0gz4_por_F4_c2 F W w0 gz hF hw0 hgz hF4W hWbound, hc.1, hc.2.1⟩

#print axioms CuadradosMagicos3x3.Nivel3.cota_w0gz4_por_F4_c2
#print axioms cota_lineal_gz_y_mejora_17F_616
#print axioms cota_bilateral_W_y_brecha_616
#print axioms generalizacion_constante_exponente_616
#print axioms estructura_constante_167042_616
#print axioms testigos_y_necesidad_616
#print axioms teorema_616_maestro

end MILO.Teorema616Verificado
