# Correspondencia entre el artículo E y Lean

[English](FORMAL_CORRESPONDENCE.md) · [Compilación y auditoría](README.es.md)

[PaperE.lean](lean/PaperE.lean) conserva todas las declaraciones anteriores. El espacio de nombres de trabajo `DLP.PaperD.Below` se conserva por continuidad con los archivos originales. Las declaraciones de esta tabla pertenecen al artículo E.

## Resultados numerados y ejemplos

| Resultado | Lean | Enunciado |
| --- | --- | --- |
| 1.1 | [PaperE.theorem_1_1](lean/PaperE.lean#L235) | Ambas estimaciones, con la constante superior fijada antes de elegir el exponente. |
| 1.2 | [PaperE.proposition_1_2](lean/PaperE.lean#L296) | Un mismo conjunto auxiliar sirve para todo subconjunto divisible, incluido el vacío. |
| 2.1 | [PaperE.lemma_2_1](lean/PaperE.lean#L332) | Toda demanda suficientemente próxima a uno admite pesos positivos entre dos múltiplos del inverso del orden. |
| 3.1 | [PaperE.lemma_3_1](lean/PaperE.lean#L367) | El máximo es único entre todas las soluciones factibles. Los potenciales y los pesos satisfacen cotas uniformes. |
| 3.2 | [PaperE.lemma_3_2](lean/PaperE.lean#L396) | La estimación vale hasta una fracción fija del orden. Toda sucesión de borrados de grado sublineal acaba dentro de ese intervalo. |
| 4.1 | [PaperE.lemma_4_1](lean/PaperE.lean#L471) | Cada índice corresponde a una aparición con signo. Hay a lo sumo 16 741 apariciones por arista. |
| 5.1 | [PaperE.proposition_5_1](lean/PaperE.lean#L514) | El conteo ordenado original exige que los ocho vértices sean distintos. Este nombre es un alias. |
| 5.2 | [PaperE.lemma_5_2](lean/PaperE.lean#L518) | Los tres modelos, cuatro vértices nuevos, las aristas que se evitan y todos los triángulos entre estos ocho vértices que contienen uno nuevo. |
| 5.3 | [PaperE.lemma_5_3](lean/PaperE.lean#L550) | Cotas separadas para vértices excluidos y grados. Se reduce a la mitad el margen disponible para satisfacer ambas restricciones. |
| 5.4 | [PaperE.corollary_5_4](lean/PaperE.lean#L577) | El enunciado reúne la equivalencia de pertenencia y la cota tras sumar los coeficientes de cada cara. |
| 8.1 | [PaperE.lemma_8_1](lean/PaperE.lean#L632) | El suceso tiene probabilidad al menos un medio. El peso disponible tiene el término cúbico de (26) y el grado residual tiene una cota explícita. |
| 9.1 | [PaperE.lemma_9_1](lean/PaperE.lean#L691) | El factor 32 permite elegir los terceros vértices sin repetir aristas de la reserva. |
| §1 | [PaperE.five_parts](lean/PaperE.lean#L1248) | Fórmula del corte máximo, divisibilidad, marcas en tres partes cualesquiera, holgura negativa y margen local positivo. |
| §1 | [PaperE.five_parts_deleted](lean/PaperE.lean#L1320) | Bloque eliminado, divisibilidad, pérdida de grado, monotonía del corte y una arista de margen local estrictamente negativo. |
| §1 | [PaperE.five_parts_orders](lean/PaperE.lean#L1383) | Para cada parámetro racional admisible existen órdenes comunes arbitrariamente grandes para ambas construcciones. |
| §1 | [PaperE.five_parts_count](lean/PaperE.lean#L1484) | El Teorema 1.1 da la estimación de entropía y la existencia de descomposiciones para ambas familias. |

## Declaraciones auxiliares

| Referencia | Fuente formal | Correspondencia |
| --- | --- | --- |
| Teorema 1.1, hipótesis explícitas | [theorem_1_1](lean/PaperE.lean#L235) | La cota superior se fija con exponente 1/48 antes de elegir el exponente variable. La optimalidad iguala los valores de entropía. |
| Corolario 5.4 | [replacement_eleven](lean/PaperE.lean#L121) · [signed_cost](lean/PaperE.lean#L152) · [lattice_iff](lean/PaperE.lean#L206) | Bastan seis términos positivos y cinco negativos. La cota de coste y la equivalencia se refieren a funciones enteras extendidas por cero fuera del grafo. |
| Teorema 1.1 | [Pieces, línea 1247](lean/Pieces.lean#L1247), `enumeration_below_three_quarters` (`PaperE.enumeration`) | Maximizador positivo, cota superior exponencial y, bajo la hipótesis de divisibilidad ordinaria, existencia y estimación logarítmica. |
| (2) y (4) | [AuditCut, línea 10](lean/AuditCut.lean#L10), `candidate_II` (`PaperE.divisible_count`) | Explicita las tres desigualdades de (2) en el caso divisible. La cota superior general figura por separado. |
| Proposición 1.2 | [Cut, línea 653](lean/Cut.lean#L653), [Pieces, línea 1236](lean/Pieces.lean#L1236) | `CutInstall` y su demostración `cut_installation` (`PaperE.installation`) fijan un solo absorbedor antes de conocer el subconjunto divisible. |
| §2 | [Unified, líneas 3393 y 10123](lean/Unified.lean#L3393), [Cut, líneas 183 y 317](lean/Cut.lean#L183) | `NashWilliams18.theorem_2_6`, `regular_of_cut`, `cut_box`, `supply` |
| §3 | [Cut, líneas 352 y 547](lean/Cut.lean#L352) | `cut_optimum` y `cut_sparse_deletion_normalized_entropy_stability` |
| §4 | [Unified, línea 10150](lean/Unified.lean#L10150), [Pieces, línea 374](lean/Pieces.lean#L374) | `certificate_of_cut` y `piece_supply`. El artículo da el argumento de las vecindades comunes bajo la hipótesis de corte. |
| Proposición 5.1 | [mH1](lean/Unified.lean#L3512), [mH2](lean/Unified.lean#L3517), [3673](lean/Unified.lean#L3673), [5585](lean/Unified.lean#L5585), [5674](lean/Unified.lean#L5674) | `mH1`, `mH2`, `IsCfg`, `lemma_14_4_configs_proof` y `lemma_14_4_configs` en `NashWilliams18` |
| Lemas 5.2 y 5.3 | [Hinges, 202](lean/Hinges.lean#L202), [1766](lean/Hinges.lean#L1766) | `private_configs` y `certificate_absorber` |
| §6 | [Pieces, líneas 386, 684 y 774](lean/Pieces.lean#L386), [cut_divisible](lean/Pieces.lean#L1056), [línea 1137](lean/Pieces.lean#L1137) | `simultaneous`, `route_refined_catalogue_edges_cut`, colocación del catálogo, `cut_divisible` y `install_cut` |
| §7 | [Cut, línea 867](lean/Cut.lean#L867) | `cut_upper` (`PaperE.upper_bound`) parte de una cota para los pesos y usa `physical_gibbs_count_upper`. |
| §§8–9 | [Proof](lean/Proof.lean#L396), [enumeration_of_cut](lean/Cut.lean#L923), [ensamblaje](lean/Cut.lean#L1513) | Empaquetamiento y terminación mediante `enumeration_from_install` aplicado a `cut_installation` en Pieces |

## Dependencia de las constantes

Elegimos $\xi=\eta=h$ antes de $s$. El enunciado conjunto anterior usa una sola constante $K$ para ambos errores y la cuantifica después de $s$. La cota superior por separado se aplica al fijar la calidad de los pesos a partir de la holgura del corte. En la sección 7 el error es a lo sumo $\pi m\sqrt{C_1/n}/3$, donde $C_1$ depende solo de $\rho$. La especialización anterior de AuditCut supone divisibilidad.

En (19) el artículo cuenta las exclusiones directamente. Lean permite excluir más opciones en cada posición.

### Entropía al quitar aristas

La observación que sigue a (13) acota cuánto puede aumentar la entropía normalizada. La [identidad para la extensión por cero](lean/R10DeletionEntropy.lean#L87) suma los potenciales de las aristas retiradas y la disminución de masa, y resta una divergencia no negativa. Al omitir esta última se obtiene la cota por tangentes del artículo. El [cálculo de la masa y la cota para la divergencia](lean/R10DeletionEntropyBound.lean#L17) también permiten acotar el cambio en el sentido opuesto después de corregir los pesos.

La [estimación en valor absoluto](lean/Cut.lean#L547) permite que se pierdan caras adicionales. En la [prueba del Lema 3.2](lean/PaperE.lean#L459) esa pérdida es cero porque conservamos todas las caras cuyas aristas sobreviven. La prueba obtiene la cota en valor absoluto antes de [elegir el sentido](lean/PaperE.lean#L467) que se usa en (12). La observación se deduce de estas pruebas. El enunciado de `PaperE.lemma_3_2` conserva la desigualdad en un solo sentido.

### Conteo de aristas privadas

La demostración abstracta original acotaba cada conjunto de aristas por $\binom{28}{2}=378$ a partir de una cota para el número de vértices. Sumaba un núcleo, a lo sumo tres bisagras de emparejamiento y seis aristas de los caminos. De ahí la cota de $4\cdot378+6=1518$ por aparición, válida cuando se desconoce el tamaño de la bisagra.

En la Tabla 1, la inyectividad conserva las trece aristas. Al retirar las cuatro aristas de los dos últimos caminos quedan nueve en el núcleo. Los tres caminos aportan seis, sin repeticiones. Cada uno de los $3k_-$ pares aporta otras trece. Para una representación con signos dada, [`root_absorber_exact`](lean/Hinges.lean#L1629) demuestra $|A_P|=15k+39k_-\le54k$ y $2|A_P|+13|P|=69k$. El conteo exacto pasa por [`certificate_absorber_exact`](lean/Hinges.lean#L1780) y [`piece_supply_exact`](lean/Pieces.lean#L311) hasta [`lemma_5_3_count`](lean/PaperE.lean#L1563), con las mismas aristas prohibidas y la misma restricción en los extremos que pertenecen a $Z$. El resultado anterior se deduce al omitir la información adicional. Las estimaciones posteriores conservan su margen original.

Para un mismo $P$, [`piece_difference`](lean/PaperE.lean#L1555) compara dos construcciones. La diferencia entre sus tamaños es $69$ veces la diferencia entre sus números de apariciones negativas. Esto se refiere a la construcción de la sección 5.2 y no establece una cota inferior para otros absorbedores.

## Tres resultados que intervienen en la demostración

1. La [estabilidad fraccional ordinaria](lean/Unified.lean#L3393) se usa antes de quitar aristas de un color en el Lema 2.1. El [argumento de corte](lean/Cut.lean#L183) varía las demandas de todas las aristas y después elimina las caras prohibidas.
2. El [conteo ordenado](lean/Unified.lean#L5585) usa la [estabilidad para paseos](lean/Unified.lean#L5465). La [definición](lean/Unified.lean#L3673) exige que los ocho vértices sean distintos. Las dieciséis coincidencias posibles con las raíces y los seis pares de posiciones nuevas cuestan a lo sumo $22N^3$ elecciones.
3. El [catálogo del grafo completo](lean/R11OrdinaryCatalogueInput.lean#L12) se llama `DLP.Round11.ordinary_refined_catalogue_complete`. Aplica el [teorema del absorbedor refinado](lean/RefinedAbsorption/Original2024/Host.lean#L166) con $q=3,r=2$. En [la aplicación en cut_divisible](lean/Pieces.lean#L1075) usamos el catálogo antes de reemplazar por caminos las aristas de la base. El identificador del [archivo original](https://github.com/jtraverso/dense-triangle-decompositions/blob/36942fd1f3366864f66ad5a627b218ca8dfd3139/R11OrdinaryCatalogueInput.lean#L12) en Git es `8e061ea321270694b95a6faa8c58cf07b0720361`.

## Relación con el artículo D

[MixedGibbs, línea 768](lean/MixedGibbs.lean#L768) coincide con el archivo del [artículo D, versión 1.0](https://github.com/jtraverso/dense-triangle-decompositions/blob/paper-d-v1.0/preprints/DEMAND/05_formalization/lean/MixedGibbs.lean#L768). El resultado `mixed_count_upper` supone holgura positiva. Para (3) usamos las cotas de los pesos que se deducen de la condición de corte. El Teorema 8.3 de D evalúa el efecto de prescribir un empaquetamiento sobre la entropía fraccional. El Lema 3.2 de E acota la pérdida al retirar cualquier conjunto disperso de aristas. La estimación (4) del conteo total no da un error relativo para la probabilidad de completar un empaquetamiento dado.

De las 246 rutas comunes a ambos proyectos, 245 tienen el mismo contenido byte por byte. En [DiffuseBox](lean/DiffuseBox.lean#L84) se conserva el nombre anterior `radius` para la función racional que en D se llama `clippedRadius`. En D se usa también `radius` para un supremo. Cada suplemento se compila desde su propio directorio.
