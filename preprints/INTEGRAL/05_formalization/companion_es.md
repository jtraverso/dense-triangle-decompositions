# Descomposiciones en triángulos en complejos simpliciales densos: suplemento común en Lean

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
jtraverso@gmail.com · ORCID 0009-0003-6068-4096

Suplemento formal común · Preprint 1.0 · 28 de noviembre de 2026  
Acompaña los DOI 10.5281/zenodo.24611003, 10.5281/zenodo.24611007

## Resumen

Este suplemento presenta las fuentes Lean del criterio de retículo para descomposiciones enteras en triángulos y de la estimación de su número mediante la entropía. Identificamos los tipos de aristas y caras, precisamos los cuantificadores de ambos enunciados finales y relacionamos las pruebas de los artículos con las declaraciones formales. Un mismo árbol de fuentes sirve para ambos artículos. Contiene las importaciones específicas del proyecto, la versión fijada de las herramientas y el registro de dependencias de mathlib.

## 1. Los dos enunciados

Para el artículo A, en **PaperAIntegralTriangleDecomposition.lean** se encuentra la declaración

~~~text
DLP.paperA_integral_triangle_decomposition
~~~

El tipo de vértices del complejo es $\mathrm{Fin}\ n$. La densidad y los dos déficits no negativos se cuantifican después del umbral para el orden. La holgura de entrada es cualquier real positivo. La primera conclusión afirma que el cociente es finito, de cardinal a lo sumo dos. La segunda, condicionada a que el cociente sea no trivial, proporciona un funcional lineal sobre las coordenadas enteras de las aristas presentes, con valores en $\mathbb Z/4$. El argumento del predicado aritmético ordinario está definido sobre pares no ordenados de vértices. Antes de la evaluación, la aplicación restringe la función al subtipo de aristas. En los vectores aritméticos ordinarios la evaluación vale cero o dos y se anula exactamente en los elementos del retículo. La equivalencia final utiliza el indicador del conjunto completo de aristas y una descomposición en caras permitidas.

Para el artículo B, en **PaperBEntropyEnumeration.lean** se encuentra

~~~text
DLP.paperB_entropy_enumeration
~~~

La constante y el umbral comunes se eligen después de $\sigma,s$ y antes del complejo. La conclusión proporciona primero pesos positivos de carga unitaria que maximizan la entropía frente a toda ponderación factible no negativa. Para ese complejo vale la cota superior multiplicativa. La pertenencia del indicador total al retículo implica la existencia y la cota del error absoluto del logaritmo. La declaración superior por separado da una constante que solo depende de $\sigma$. Al reunir ambas estimaciones se pueden obtener testigos distintos del máximo. Aplicar a cada uno la desigualdad de optimalidad del otro identifica sus valores objetivos.

## 2. La codificación

El tipo de una arista del esqueleto es un par no ordenado con prueba de que está presente. El tipo de una cara es un conjunto de vértices con prueba de pertenencia al complejo. La entrada de la matriz no orientada vale uno cuando la cara contiene la arista y cero en otro caso. Por ello, sumar sobre el subtipo de aristas no introduce un factor de orientación en la masa $|E|/3$. La codificación tipada hace corresponder exactamente los triángulos permitidos con las caras del complejo. El predicado **IsPhysical** significa que el indicador del conjunto de aristas especificado pertenece al retículo permitido. La prueba de existencia de una descomposición tiene un tipo distinto. La distinción importa al sustraer un empaquetamiento parcial de un complejo compatible.

Las fuentes conservan los nombres del desarrollo. Cada fila indica un módulo del archivo. Las importaciones directas y el SHA-256 de cada fuente figuran en **lean/imports.json**.

| Artículo A | Módulo de entrada |
| --- | --- |
| Testigos ordenados, simetría de raíces y filas difíciles | R14HostSlices, R14HardSlices |
| Absorción de una raíz | R14SingleAbsorber |
| Colocación de pares y disponibilidad de raíces disjuntas | R14PairPlacement, R14CubicSupply |
| Generadores ordinarios y relaciones impares cortas | R15OrdinaryGeneration, R15HostShortRelation |
| Cociente y funcional módulo cuatro | R14LatticeIndex, R14ModFourIndex |
| Conmutador físico y banco de paridad | R14HardPhysicalSwitch, R14IndexedBankPlacement |
| Catálogo ordinario refinado e instalación | R11OrdinaryCatalogueInput, R14InstalledPhysicalReserve |
| Cubrimiento determinista y tolerancia fija | R16DeterministicCover, R16FixedToleranceEndpoint |
| Elección uniforme de la reserva | R14UniformReserveSupply, R16UniformSupplyEndpoint |

El catálogo ordinario utiliza el teorema de absorción refinada de Delcourt y Postle. La cota de multiplicidad interviene al instalar numerosos dispositivos privados. El resultado de emparejamientos ponderados proviene del teorema de emparejamientos seudoaleatorios de Ehard, Glock y Joos, en la forma que requiere la prueba de tolerancia fija. El árbol transitivo contiene estas fuentes y las de absorción física tipada.

| Artículo B | Módulo de entrada |
| --- | --- |
| Estacionariedad, entropía relativa e inversión en enlaces | R10GibbsStationarity, R10GibbsKL, R10LinkPotential |
| Cotas de los potenciales | R10UniformGibbs |
| Exposición de una arista, pruebas de umbral e integral | R10HostPriorityTests, R10UpperEntropyIntegral |
| Eliminación de una reserva y comparación de objetivos | R10CountingEntropyTransfer |
| Estimaciones con parada e historias buenas simultáneas | R08PowerHistoryBudgets, R10PowerGoodHistories |
| Cubrimiento de reserva sin conflictos y completación física | R11ReserveCoverLLL, R10PhysicalGibbsLowerBound |
| Instalación de la reserva a escala de potencia | R14PowerPhysicalReserve |
| Estimaciones uniformes unilaterales | PaperBUniformUpper, PaperBUniformLower |

Para seguir el exponente de la mejora, se puede empezar por **PaperBUniformLower**. La elección de exponentes entra en la cota para las historias buenas del complejo residual. Su estimación de grado se usa en el cubrimiento sin conflictos. La transferencia de entropía por eliminación dispersa devuelve el conteo al complejo original. En la dirección opuesta, la integral figura en **R10UpperEntropyIntegral**. Su parámetro es la raíz cuadrada del tope del peso de las caras. Sustituyendo $W/n$ por el tope y $2|E|\le n^2$ en **PaperBUniformUpper** se obtiene $\pi\sqrt W/6$ como coeficiente de $n^{3/2}$.

## 3. Fuentes y reproducción

El archivo contiene 634 módulos importados del proyecto y el módulo de entrada **DenseTrianglePapers.lean**. De los 634, 275 corresponden al desarrollo de los presentes artículos, 29 al de DLP, 224 a absorción refinada y 106 a absorción física tipada. Las importaciones del enunciado final del artículo A alcanzan por sí solas 507 módulos. Estos números cuentan módulos, incluidas definiciones compartidas, y no enunciados de teoremas. Las importaciones terminales de mathlib y de la distribución de Lean se enumeran por separado. El paquete usa Lean 4.35.0-rc3 y la revisión de mathlib

~~~text
c55e6e786f49471c72fbddbec5415808896aec1e
~~~

Desde el directorio **lean** del archivo, los comandos de reproducción son

~~~sh
lake exe cache get
lake build DenseTrianglePapers
lake env lean DenseTrianglePapers.lean
~~~

Estos comandos descargan la caché de mathlib, compilan la biblioteca común e imprimen las dos listas de axiomas. El módulo de entrada importa ambos enunciados finales. El artículo B importa A y los módulos de las cotas unilaterales. Las dos líneas de **endpoint-audit.txt** enumeran **propext**, **Classical.choice** y **Quot.sound**.

La compilación archivada en Linux del módulo común reprodujo los dos informes de axiomas. Las fuentes y revisiones de las dependencias de esta edición coinciden con las de aquella compilación. Se repitió por separado la verificación de seis módulos de extensión y se imprimieron 24 declaraciones. Una compilación limpia e independiente del proyecto histórico R6 reprodujo los informes de axiomas de sus 504 declaraciones en el orden original. Cada informe contiene únicamente axiomas del mismo conjunto de tres elementos. Los registros de la edición identifican las huellas de las fuentes y la ejecución del núcleo correspondientes a cada verificación.

### Factibilidad fraccional y reserva dispersa

Para los interceptos ampliados, se pueden comparar los módulos de redistribución y análisis optimizado del árbol DLP con la Proposición 1.2 del artículo A. El cálculo racional independiente de **research/check.py** desarrolla el numerador de grado seis en seis intervalos y calcula todos los coeficientes de Bernstein. Su salida registra los mínimos y las holguras exactas del ejemplo multipartito. El archivo **research/check.wl** da el cálculo polinómico en Wolfram Language.

La reserva dispersa común a ambos artículos se enuncia en el Lema 6.1 del artículo A. La nota **research/EXTENSIONS.md** deduce el conteo condicionado, da un empaquetamiento prescrito no extensible y comprueba la afirmación de estabilidad propuesta ante cambios del esqueleto. El archivo adicional **research/PrescribedPacking.lean** desarrolla la biyección por eliminación. Para comprobarlo después de compilar el proyecto, se ejecuta desde el directorio **lean** del archivo

~~~sh
lake env lean ../research/PrescribedPacking.lean
~~~

## 4. El corte de vértices y las caras prescritas

El Teorema 8.1 del artículo A parte del representante del Teorema 1.1. La declaración **paperA_cut_membership** recibe las hipótesis originales de densidad y un cociente no trivial. Produce etiquetas de vértices y prueba la equivalencia entre la pertenencia de la columna de un triángulo ordinario y la paridad de la suma de cuatro etiquetas para un vértice de relleno permitido. Las declaraciones auxiliares prueban la unicidad de las etiquetas salvo traslación y la invariancia de los coeficientes impares al cambiar de levantamiento. La reconstrucción a partir de seis bits es una consecuencia escrita del cálculo sobre el tetraedro.

Para el Corolario 8.2 del artículo A, **avoid_all_but_one** recibe el complejo compatible original y un conjunto de caras conservadas. Una cota para el número de caras eliminadas por arista da una descomposición exacta después de restaurar a lo sumo una cara. El cálculo separado del índice prueba estabilidad para subgrupos anidados. Para la Proposición 7.1 del artículo B, **extension_sum** prueba el conteo finito de incidencias. Las estimaciones de productos, el ejemplo extremo y la comparación con Tang y Zhao se desarrollan por escrito.

Las fuentes adicionales y sus informes de axiomas se encuentran en **research/extensions/**. Tras compilar el proyecto común, se copian **ExtensionLemmas.lean** y **FaceAvoidance.lean** de esa carpeta al directorio **lean** del proyecto. Allí se ejecuta

~~~sh
lake env lean -o .lake/build/lib/lean/ExtensionLemmas.olean ExtensionLemmas.lean
lake env lean FaceAvoidance.lean
~~~

Estos módulos se comprobaron por separado contra las dependencias compiladas. La raíz común importa los enunciados finales de ambos artículos. Los módulos adicionales documentan las extensiones posteriores y se verifican con los comandos anteriores.

## 5. Restricción del esqueleto y prescripción de un empaquetamiento

La Proposición 8.3 del artículo A usa **sparse_character_kernel** y **paperA_original_odd_character** en **ParityAfterPrescription.lean**. La primera declaración restringe el carácter original módulo cuatro al esqueleto menor e identifica su núcleo. La segunda proporciona una arista de coeficiente impar. La prueba escrita muestra que las etiquetas recuperan el mismo corte en el nuevo esqueleto conexo. Las declaraciones **restore_character_face** y **paperA_residual_parity** cubren las dos alternativas de completación. El ejemplo de las dos caras individualmente extensibles se deduce por escrito.

Para la Proposición 8.1 del artículo B, **entropy_response** identifica el cambio del objetivo al suprimir un empaquetamiento. La declaración **divergence_le_load_sq** controla el costo entrópico de reequilibrar los pesos restantes por el cuadrado del defecto de carga residual, y **abs_entropy_response_le** combina ambos costos. Estas declaraciones están en **FixedPacking.lean**. La estimación de incidencia para enlaces densos y la aplicación de la fórmula fraccional a un resto compatible se desarrollan en la prueba escrita. El módulo **RootedStar.lean** da la identidad de cardinales de un paso al intercambiar compañeros y la identidad del producto para prescripciones sucesivas. El módulo **SmallSupport.lean** prueba la cota para aristas incidentes con pocas caras con soporte. Usa el teorema de evitación de A. La obstrucción logarítmica y la estimación del punto medio para la estrella se deducen por escrito. La identidad general conserva la diferencia de los dos restos de enumeración.

El archivo contiene las fuentes, las notas de prueba y los informes previos de axiomas documentados en **research/fixed-packing/README.md** y **research/parity-after-prescription/README.md**. Estas fuentes son independientes de la entrada común. Para repetir las verificaciones de extensión, se copian **ExtensionLemmas.lean**, **FaceAvoidance.lean**, **ParityAfterPrescription.lean**, **FixedPacking.lean**, **RootedStar.lean** y **PrescribedPacking.lean** al proyecto Lean compilado. Se elaboran **ExtensionLemmas.lean** y luego **FaceAvoidance.lean** con la opción de salida indicada, de modo que **ParityAfterPrescription.lean** pueda importarlos. Los otros tres módulos del replay pueden elaborarse por separado. Para verificar **SmallSupport.lean**, se elabora primero **FixedPacking.lean** con la opción de salida y se reutiliza **FaceAvoidance.lean** ya compilado.

Las cotas explícitas de colocación del Lema 5.1 del artículo A, el rango cuadrático de la Proposición 7.1 del artículo B y la obstrucción en complejos de la Proposición 8.3 del artículo B son deducciones escritas en esta edición. La declaración Lean del conteo medio prueba la identidad de doble conteo. Las cotas de productos de la prueba de la Proposición 7.1 dan el rango enunciado.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

ChatGPT/Codex (OpenAI) ayudó en el desarrollo en Lean, la revisión de las constantes y la preparación del manuscrito. Lean y mathlib se utilizaron para comprobar los enunciados formales identificados en el suplemento común. El autor es responsable de los argumentos, las citas, el código y la presentación.

## Referencias

[1] M. Delcourt, T. Lesgourgues and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. <https://arxiv.org/abs/2611.28360v1>

[2] M. Delcourt and L. Postle. *Refined absorption: a new proof of the existence conjecture*. <https://arxiv.org/abs/2402.17855>

[3] S. Ehard, S. Glock and F. Joos. *Pseudorandom hypergraph matchings*. Combinatorics, Probability and Computing 29 (2020), 868–885. <https://arxiv.org/abs/1907.09946>
