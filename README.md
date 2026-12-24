# Teorema #616 de MILO — Consecuencia bilateral $w_0 g_z^4 < 167\,042 F^4$ y cotas lineales en $c = 2$ (`cota_w0gz4_por_F4_c2`)

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)  
**Fecha / Date:** 2026-12-23  
**Fuente oficial en MILO / Official source in MILO:** `FORMAL_N3/AuditoriaSeccion8_13.lean` (Sección 8.13, líneas 187–202)  
**Identificador formal / Formal identifier:** `CuadradosMagicos3x3.Nivel3.cota_w0gz4_por_F4_c2`  
**Verificación / Verification:** Lean 4.36.0 + Mathlib (`EXIT_CODE_1 = 0`, `EXIT_CODE_2 = 0`, `0 sorry`, `0 sorryAx`, sin `native_decide`, solo axiomas estándar) + SymPy 1.14.0 (`ALL_OK`).

---

## Español

### Enunciado formal

Sean $F, W, w_0, g_z \in \mathbb{Z}$ tales que $F > 0$, $w_0 > 0$, $g_z > 0$, $F^4 < W$ y $w_0 g_z^4 W < 167\,042 F^8$. Entonces:

$$w_0 g_z^4 < 167\,042 F^4 = 2 (17 F)^4.$$

### Extensión estructural certificada (Motores 1–5 y Teorema Maestro)

1. **Motor 1 (`cota_lineal_gz_y_mejora_17F_616`):** extracción de raíz cuarta entera: $g_z < 21 F$ en general, $w_0 < 167\,042 F^4$, y mejora exacta $g_z < 17 F$ cuando $w_0 \ge 2$.
2. **Motor 2 (`cota_bilateral_W_y_brecha_616`):** encapsulamiento bilateral $F^4 + 1 \le W < 167\,042 F^8$, refinamiento por brecha $w_0 g_z^4 (F^4 + 1) < 167\,042 F^8$ y cota $w_0 g_z^4 \le 83\,520$ en $F = 1$.
3. **Motor 3 (`generalizacion_constante_exponente_616`):** generalización paramétrica a toda constante $C \in \mathbb{Z}$ y todo exponente $k \in \mathbb{N}$: $F^k < W \land A W < C F^{2k} \implies A < C F^k \land C > 0$.
4. **Motor 4 (`estructura_constante_167042_616`):** factorización exacta $167\,042 = 2 \cdot 17^4 = 2 \cdot 289^2$, $20^4 < 167\,042 < 21^4$ e identidad $167\,042 F^4 = 2 (17 F)^4$.
5. **Motor 5 (`testigos_y_necesidad_616`):** testigo admisible en $F = 1$ ($(W, w_0, g_z) = (2, 1, 16)$) y contraejemplo $(2, 1, 167\,042, 2)$ probando la necesidad estricta de $F^4 < W$.

### Delimitación honesta del alcance

Certifica incondicionalmente el Teorema `#616` (`cota_w0gz4_por_F4_c2`) y sus cinco motores estructurales sobre $\mathbb{Z}$. No cierra globalmente $c = 2$, Nivel 3 ($N_3$) ni el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Formal statement

Let $F, W, w_0, g_z \in \mathbb{Z}$ satisfy $F > 0$, $w_0 > 0$, $g_z > 0$, $F^4 < W$, and $w_0 g_z^4 W < 167\,042 F^8$. Then:

$$w_0 g_z^4 < 167\,042 F^4 = 2 (17 F)^4.$$

### Certified structural extension (Engines 1–5 and Master Theorem)

1. **Engine 1 (`cota_lineal_gz_y_mejora_17F_616`):** fourth-root extraction yielding $g_z < 21 F$, $w_0 < 167\,042 F^4$, and $g_z < 17 F$ whenever $w_0 \ge 2$.
2. **Engine 2 (`cota_bilateral_W_y_brecha_616`):** bilateral sandwich $F^4 + 1 \le W < 167\,042 F^8$, gap refinement, and $w_0 g_z^4 \le 83\,520$ for $F = 1$.
3. **Engine 3 (`generalizacion_constante_exponente_616`):** parametric generalization to any constant $C$ and exponent $k \in \mathbb{N}$.
4. **Engine 4 (`estructura_constante_167042_616`):** exact factorization $167\,042 = 2 \cdot 17^4 = 2 \cdot 289^2$ and $20^4 < 167\,042 < 21^4$.
5. **Engine 5 (`testigos_y_necesidad_616`):** admissible witness at $F = 1$ and counterexample proving strict necessity of $F^4 < W$.

### Honest scope

Unconditionally certifies Theorem `#616` (`cota_w0gz4_por_F4_c2`) and its five structural engines over $\mathbb{Z}$. It does not globally close $c = 2$, Level 3 ($N_3$), or the strictly positive $9/9$ magic square of squares problem for $\omega(E) \ge 4$.

---

## Archivos del paquete / Package contents (12 files)

1. `Articulo_Cientifico_Teorema_616.pdf` / `Articulo_Cientifico_Teorema_616.tex`
2. `Demostracion_Completa_Teorema_616.pdf` / `Demostracion_Completa_Teorema_616.tex`
3. `README.md`
4. `Teorema616CotaW0GZ4C2.lean`
5. `Teorema616CotaW0GZ4C2Verificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`
