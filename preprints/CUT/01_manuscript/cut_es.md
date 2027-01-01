# Conteo de descomposiciones en triángulos permitidos por debajo del umbral de Nash–Williams con una condición de corte

**Juan Pablo Traverso Gianini**  
Investigador independiente, Santiago, Chile  
[jtraverso@gmail.com](mailto:jtraverso@gmail.com)  
[ORCID 0009-0003-6068-4096](https://orcid.org/0009-0003-6068-4096)

**Artículo E · Preprint 1.0 · 1 de enero de 2027**  
<https://doi.org/10.5281/zenodo.25878152> · [Serie](https://github.com/jtraverso/dense-triangle-decompositions) · [Artículos A–D](https://github.com/jtraverso/dense-triangle-decompositions/blob/main/SERIES.md)

## Resumen

Cuando el grado mínimo baja apenas de $3n/4$, basta un corte para impedir que el grafo se descomponga en triángulos, aun si se cumplen las condiciones de divisibilidad. En grafos divisibles de orden suficientemente grande, Delcourt y Postle permiten una pequeña pérdida lineal en el grado si el corte máximo queda una fracción fija por debajo de $n^2/4$. ¿Cuántas descomposiciones quedan si además prohibimos algunos triángulos? Para cada $\rho>0$ suficientemente pequeño existen $\xi,\eta>0$ con la siguiente propiedad. Sea $G$ un grafo con $n$ vértices, $m$ aristas, grado mínimo al menos $(3/4-\xi)n$ y ningún corte mayor que $(1-\rho)n^2/4$. Por cada arista prohibimos a lo sumo $\eta n$ triángulos que la contienen. Si todos los grados son pares y $3\mid m$, probamos que para $n$ suficientemente grande el número de descomposiciones no ordenadas en triángulos permitidos es

$$
 \exp\{S^*-2m/3+O_{\rho,s}(n^{2-s})\}
$$

para todo $0<s<1/24$ fijo. Aquí $S^*$ es la entropía máxima de una descomposición fraccional en triángulos permitidos. Al representar un ciclo corto como suma de triángulos con signos pueden aparecer triángulos prohibidos. Usamos las bisagras de Delcourt y Postle para sustituir cada aparición por tres caminos. Al emparejar en cada arista caminos de signos opuestos podemos completar el empaquetamiento con triángulos permitidos.

MSC 2020: 05A16, 05B07, 05C70. Palabras clave: descomposición en triángulos, entropía máxima, corte máximo, absorción refinada.

## 1. El problema de conteo

En este quinto artículo de la serie sobre descomposiciones en triángulos y enumeración combinatoria retomamos el problema de conteo del artículo B [4]. Si conocemos el tamaño del mayor corte, ¿cuánto puede bajar el grado mínimo? Empecemos con un corte tan grande como sea posible.

Dividimos $n$ vértices en dos partes iguales y unimos cada vértice de una parte con todos los de la otra. Dentro de cada parte tomamos un grafo regular de grado $n/4-2$. Para $24\mid n$ basta ordenar los vértices de cada parte en un círculo y unir cada uno con sus $n/8-1$ vecinos más próximos en cada sentido. Todos los grados son pares y el número de aristas es

$$
 m=\frac n2\left(\frac{3n}4-2\right)=\frac{3n^2}8-n,
$$

que es múltiplo de tres. Un triángulo cubre a lo sumo dos aristas del corte. Tendríamos que cubrir $n^2/4$ de ellas con $m/3$ triángulos, pero $2m/3=n^2/4-2n/3$. El mismo cálculo descarta que se puedan asignar pesos fraccionales que sumen uno en cada arista.

En este ejemplo al grado mínimo solo le faltan dos unidades para llegar a $3n/4$. Admitiremos una pérdida lineal en $n$ e incluso prohibiremos algunos triángulos por arista, siempre que todos los cortes queden una fracción fija por debajo de $n^2/4$.

Sea $G=(V,E)$ un grafo simple etiquetado con $n$ vértices y $m$ aristas. Sea $H$ una familia de triángulos de $G$. Llamaremos *caras* o *triángulos permitidos* a sus elementos. Para $uv\in E$ ponemos

$$
 L_{uv}=\{w:uvw\in H\},\qquad k_{uv}=|L_{uv}|,\qquad
 f_{uv}=|(N(u)\cap N(v))\setminus L_{uv}|.
$$

Así, $f_{uv}$ solo cuenta los triángulos prohibidos cuyas tres aristas están presentes. Denotamos por $\mathcal D$ el conjunto de particiones no ordenadas de $E$ en caras. Un conjunto de aristas es *divisible* si su tamaño es múltiplo de tres y todos sus grados son pares.

Sea $M$ la matriz de incidencia entre aristas y caras, con $M_{eT}=1$ si $e\subset T$ y cero en otro caso. Usamos logaritmos naturales y el convenio $0\log 0=0$. Escribimos

$$
 b=m/3,\qquad S(x)=-\sum_{T\in H}x_T\log x_T,\qquad
 S^*=\max_{x\ge0,\ Mx=\mathbf1}S(x). \tag{1}
$$

Al sumar las ecuaciones de las aristas obtenemos $\sum_T x_T=b$. Esta identidad también explica la obstrucción del primer ejemplo. Si (1) es factible, todo corte tiene a lo sumo $2b$ aristas.

**Teorema 1.1.** Para cada $\rho>0$ suficientemente pequeño existen $\xi,\eta>0$ con la siguiente propiedad. Fijemos $0<s<1/24$. Para $n$ suficientemente grande supongamos que

$$
 \delta(G)\ge(3/4-\xi)n,\qquad
 \operatorname{MaxCut}(G)\le(1-\rho)n^2/4,\qquad
 f_{uv}\le\eta n\quad(uv\in E). \tag{2}
$$

Entonces (1) tiene un maximizador estrictamente positivo y

$$
 |\mathcal D|\le \exp\{S^*-2b+O_\rho(n^{3/2})\}. \tag{3}
$$

Si $E$ es divisible, entonces $\mathcal D\ne\varnothing$ y

$$
 \left|\log|\mathcal D|-(S^*-2b)\right|\le K_{\rho,s}n^{2-s}. \tag{4}
$$

El orden a partir del cual vale el resultado solo depende de $\rho,s$.

Para dar un ejemplo estrictamente por debajo de $3n/4$, tomemos un grafo completo de cinco partes. Una parte tiene proporción $1/4+x$ y cada una de las otras cuatro tiene proporción $3/16-x/4$, con $x$ racional y $0<x<\min(\xi,1/100)$. Elegimos $n$ de modo que los cinco tamaños sean múltiplos de seis. El grafo es divisible y tiene grado mínimo $(3/4-x)n$.

Si fijamos la posición de las otras cuatro partes, el tamaño del corte es una función afín del número de vértices de la parte restante que quedan a un lado. Por lo tanto, podemos maximizar el corte sin dividir ninguna parte. La mayor unión de partes de tamaño a lo sumo $n/2$ tiene proporción $7/16+3x/4$. El cociente entre el tamaño del corte máximo y $n^2/4$ es

$$
 1-4(1/16-3x/4)^2<0.99.
$$

Para $\rho\le 1/100$ se cumple la condición de corte. En cada una de tres partes distintas marcamos $\lfloor\eta n/2\rfloor$ vértices, reduciendo $\eta$ si hace falta. Podemos prohibir todos los triángulos que tienen un vértice marcado en cada una de esas partes. Para cada par de vértices marcados se pierden a lo sumo $\lfloor\eta n/2\rfloor$ opciones para el tercer vértice.

### 1.1. Relación con los trabajos anteriores

Delcourt y Postle [1] demostraron la conjetura de Nash–Williams para grafos de orden suficientemente grande. Cuando se permiten todos los triángulos, su Teorema 1.7 ya da la existencia para grafos divisibles de orden grande bajo las dos primeras cotas de (2), con una elección adecuada de $\xi$. Usamos dos partes de su demostración. El Teorema 2.6 da pesos fraccionales acotados sobre los triángulos ordinarios. El Lema 14.4 proporciona bisagras con raíz en dos triángulos que comparten una arista. Usamos el conteo ordenado de [7], que enunciamos en la Proposición 5.1. Para variar las demandas fraccionales quitamos aristas. Para alcanzar el grado que exige el conteo de bisagras añadimos vértices.

Delcourt, Lesgourgues y Postle [2] miden dos deficiencias. Escribimos $\delta(G)\ge(1-d_1)n$ y $f_{uv}\le d_2n$. Los artículos A y B [3, 4] tratan la región $d_1/(137/637)+d_2/(137/500)<1$ con holgura fija. El artículo A caracteriza la existencia mediante la pertenencia de $\mathbf1$ al retículo generado por las columnas permitidas. El artículo B cuenta las descomposiciones bajo esa condición. Incluso para $d_2=0$ esta región exige grado mínimo mayor que $(500/637)n$. El artículo C [13] trata el caso en que están presentes todas las aristas. Determina el umbral exacto de codegrado para la existencia de un sistema de ternas de Steiner y describe las obstrucciones cerca de ese umbral.

En el artículo D [14] preguntamos cuánto pueden variar por separado las demandas de las aristas. Sea $\sigma=1-4d_1-3d_2$. Para $\sigma>0$, todo vector de demandas a distancia a lo sumo $\sigma/3$ de $\mathbf1$ en la norma del máximo es factible. El mayor radio universal es asintótico a $\sigma/2$ cuando $\sigma$ tiende a cero. El suplemento en Lean de [14] también demuestra la cota superior de entropía de (3) en toda esta región, con una constante que depende de $\sigma$.

Ninguna de las dos hipótesis de densidad implica la otra. Si se permiten todos los triángulos, el grafo completo tiene holgura positiva para $n$ grande, pero su mayor corte tiene $\lfloor n^2/4\rfloor$ aristas y viola (2) para todo $\rho>0$ fijo en cuanto $n$ es suficientemente grande. En sentido contrario, la cota de corte de Delcourt y Postle nos permite variar las demandas incluso cuando $4d_1+3d_2>1$.

En el ejemplo de cinco partes, $d_1\ge1/4+x$, de modo que $\sigma\le-4x$ aun si permitimos todos los triángulos. Sin embargo, el criterio local de Liu [15] todavía da la factibilidad fraccional para la demanda unitaria. En efecto, los extremos de cada arista tienen al menos $(9/16-3x/4)n$ vecinos comunes y el grado máximo es $(13/16+x/4)n$. Por lo tanto, $3k_{uv}-2\max\{\deg u,\deg v\}\ge(1/16-11x/4-3\eta)n>0$ para $\eta\le1/100$.

Con un pequeño cambio deja de cumplirse también el criterio local. Elegimos $n$ de modo que $n/16$ sea asimismo múltiplo de seis. En cada una de dos partes menores elegimos $n/16$ vértices y borramos todas las aristas entre los dos conjuntos elegidos. En cada vértice afectado quitamos un número par de aristas y en total quitamos un múltiplo de tres. Ningún corte aumenta. Los grados afectados bajan a $(3/4+x/4)n$. Tomemos $u$ en la parte mayor y $v$ en uno de los dos conjuntos. Aun si se permiten todos los triángulos, $k_{uv}=(1/2-3x/4)n$, de modo que $3k_{uv}-2\deg v=-11xn/4<0$. El Teorema 1.1 sigue dando el conteo de las descomposiciones.

El Lema 2.1 permite variar las demandas lo suficiente para controlar los pesos. Para la cota inferior, la Proposición 1.2 proporciona un mismo absorbedor para todos los restos divisibles de una reserva dispersa. De ahí que en (4) baste la divisibilidad ordinaria.

El término de entropía y la corrección de dos unidades por bloque aparecen también en el conteo de emparejamientos perfectos de hipergrafos de Dirac de Kwan, Safavi y Wang [5]. En nuestro problema de emparejamiento los $m$ vértices son las aristas del grafo y las hiperaristas son los triángulos permitidos. Los grados son de orden $\sqrt m$ y cada par pertenece a lo sumo a una hiperarista. En este régimen usamos los argumentos de exposición y empaquetamiento del artículo B. Cambian los pesos de que disponemos para el empaquetamiento y la forma de cubrir el resto.

### 1.2. Lo que debemos elegir de antemano

Para tomar uniones o diferencias identificamos cada grafo sobre $V$ con su conjunto de aristas. Denotamos por $\Delta X$ el grado máximo de un conjunto de aristas $X$. Siempre exigimos que las particiones de subconjuntos de $E$ usen caras de $H$, salvo cuando admitamos expresamente triángulos ordinarios.

**Proposición 1.2.** Elijamos $\xi,\eta$ suficientemente pequeños en función de $\rho$ y supongamos que se cumple (2). Fijemos $0<\zeta<1/4$. Para todo $n$ suficientemente grande y todo $X\subseteq E$ con $\Delta X\le2n^{1-\zeta}$ existe un conjunto $A\subseteq E\setminus X$ con

$$
 \Delta(X\cup A)=O_{\rho,\zeta}(n^{1-\zeta}) \tag{5}
$$

tal que $A\cup R$ admite una partición en triángulos permitidos para todo $R\subseteq X$ divisible.

Antes de iniciar el empaquetamiento reservamos $X$ y apartamos $A$. Una vez detenido el proceso, usamos dos aristas de $X$ para cubrir cada arista que queda fuera de $X\cup A$. Solo entonces conocemos el conjunto $R$ que quedó sin usar. ¿Por qué incluir $R=\varnothing$ en la Proposición 1.2? Porque así sabemos que el propio $A$ admite una partición. Al terminar, sabemos que $A\cup R$ es divisible. Al quitar $A$ deducimos que el resto que efectivamente nos quedó también lo es.

Pensemos en las tres aristas de un triángulo prohibido. Forman un conjunto divisible y el propio triángulo las representa con costo uno como suma con signos de triángulos ordinarios. Sin embargo, no podemos usar ese triángulo en ninguna de las dos particiones que necesitamos. En las secciones 4 a 6 construimos ambas particiones con las mismas aristas auxiliares. Comenzamos por los pesos del empaquetamiento, que haremos en el grafo que queda al retirar $X\cup A$.

## 2. Variación de las demandas de las aristas

Fijemos $\rho$ como en el Teorema 1.1. Tomaremos $\xi=\eta=h$ para cierto $h=h(\rho)>0$ suficientemente pequeño. Fijamos todas las cotas superiores de $h$ antes de elegir los exponentes del empaquetamiento. Podemos suponer que $h\le1/4096$. Hasta el final de la sección 3 admitimos la cota de grado más débil $(3/4-2h)n$ y conservamos las otras dos cotas de (2) con $\eta=h$. Así podemos quitar hasta $hn$ aristas en cada vértice. Al quitar aristas conservamos toda cara cuyas tres aristas sobreviven. Ni los valores de $f_{uv}$ en las aristas que quedan ni el tamaño de ningún corte pueden aumentar. Salvo indicación contraria, las constantes de las secciones 2 a 5 pueden depender de $\rho$.

Un vector $w$ de pesos de las caras induce una carga $(Mw)_e$ en la arista $e$. Para acotar los pesos individuales cuando las cargas son unitarias aprovecharemos que podemos variar todas las cargas a la vez.

**Lema 2.1.** Existen $\tau,c,C>0$ que solo dependen de $\rho$ tales que para todo vector de demandas $z$ con $\|z-\mathbf1\|_\infty\le\tau$ hay una solución de

$$
 Mw=z,\qquad c/n\le w_T\le C/n\quad(T\in H). \tag{6}
$$

**Demostración.** Aplicamos [1, Teorema 2.6] con parámetro $\rho/2$. Obtenemos $\varepsilon>0$ y $C_0\ge1$. Todo subgrafo generador de $G$ con grado mínimo al menos $(3/4-\varepsilon)n$ admite una descomposición fraccional en sus triángulos ordinarios con pesos a lo sumo $C_0/n$. En caso contrario tendría un corte de tamaño al menos $(1-\rho/2)n^2/4$, en contradicción con (2).

Fijemos un entero $\ell\ge4/\varepsilon$ y pongamos

$$
 \kappa=\frac1{2\ell},\qquad C_2=(1+\kappa)C_0.
$$

Tomamos $2h\le\varepsilon/2$ y $C_2h\le \kappa/4$. Numeramos los vértices de $0$ a $n-1$ y damos a cada arista como color la suma de los números de sus extremos módulo $\ell$. En cada vértice, todos los vecinos unidos a él por aristas de un mismo color tienen el mismo residuo. Por lo tanto, cada color tiene grado máximo a lo sumo $\lfloor n/\ell\rfloor+1\le\varepsilon n/2$ para $n$ grande.

Consideremos el conjunto de cargas $M[0,C_2/n]^H$. Para demostrar que este conjunto compacto y convexo contiene una caja, comparamos los máximos de cada funcional lineal en ambos conjuntos. Para un vector real $y$ indexado por las aristas ponemos

$$
 P_+=\sum_{y_e>0}y_e,\qquad P_-=-\sum_{y_e<0}y_e.
$$

Algún color reúne al menos $P_-/\ell$ de la masa negativa. Quitamos las aristas negativas de ese color. Todas las aristas con coeficiente positivo sobreviven. La cota de grado todavía permite aplicar [1, Teorema 2.6].

Multiplicamos los pesos que obtenemos por $1+\kappa$ y damos peso cero a los triángulos que desaparecieron al quitar esas aristas. El producto escalar de $y$ con las cargas resultantes es al menos

$$
 (1+\kappa)(P_+ - P_- + P_-/\ell)\ \ge\ P_+ - P_- + \kappa(P_+ + P_-), \tag{7}
$$

pues $1/\ell=2\kappa$. Todavía puede haber triángulos prohibidos de peso positivo. Al anular todos esos pesos, la carga de cada arista disminuye a lo sumo en $C_2h$. En la dirección $y$ perdemos a lo sumo $C_2h\|y\|_1$. Los pesos que quedan pertenecen a $[0,C_2/n]^H$ y dan un producto escalar al menos igual a

$$
 \langle y,\mathbf1\rangle+(3\kappa/4)\|y\|_1.
$$

Este es el máximo del funcional en la caja de radio $3\kappa/4$ con centro en $\mathbf1$. El teorema de separación da la inclusión. En particular, queda incluida la caja de radio $\kappa/2$.

Por último, damos peso $\kappa/(4n)$ a cada cara. Su contribución en cada arista es a lo sumo $\kappa/4$. Si $\|z-\mathbf1\|_\infty\le \kappa/4$, restamos esas contribuciones, resolvemos la demanda restante en la caja de radio $\kappa/2$ y volvemos a sumar los pesos iniciales. Obtenemos (6) con $\tau=c=\kappa/4$ y $C=C_2+\kappa/4$. $\square$

El color que usamos en (7) puede depender de todo el vector $y$. Para examinar una dirección basta una sola elección de aristas que quitar. En ningún momento necesitamos una descomposición entera del grafo que queda.

## 3. Los pesos de cada cara

Sea $\nu$ una solución de (6) para la demanda unitaria. Al maximizar la entropía puede aumentar el peso de una cara. Por eso las cotas para $\nu$ no dan por sí solas las mismas cotas para el maximizador. Usamos los potenciales de las aristas de [4, sección 2]. En el artículo D [14, Proposición 8.1] la variación de las demandas en una caja pequeña permite acotar la suma de los valores absolutos de los potenciales. Aquí el Lema 2.1 nos da esa caja. Para acotar cada potencial con los grados menores de (2) estimamos juntas las contribuciones de los dos extremos.

**Lema 3.1.** El maximizador $\mu$ de (1) es único y positivo. Existen números reales $\lambda_e$ tales que

$$
 \log(n\mu_T)=\sum_{e\subset T}\lambda_e,\qquad
 |\lambda_e|\le B,\qquad c_1/n\le\mu_T\le C_1/n, \tag{8}
$$

donde $B,c_1,C_1$ solo dependen de $\rho$ y $c_1>0$.

**Demostración.** Cada peso factible es a lo sumo uno. La compacidad y la concavidad estricta dan existencia y unicidad. En una coordenada nula la derivada direccional hacia $\nu$ es $+\infty$, mientras que en las coordenadas positivas las derivadas son finitas. Por lo tanto, $\mu$ es positivo. La derivada en $\mu$ se anula en $\ker M$, de modo que pertenece al espacio generado por las filas de $M$. Como cada columna contiene tres unos, este espacio contiene los vectores constantes. Obtenemos la primera identidad de (8).

**La suma sobre todas las aristas.** Para vectores positivos ponemos

$$
 D(p\|q)=\sum_T\bigl(p_T\log(p_T/q_T)-p_T+q_T\bigr).
$$

Cada sumando es no negativo. Tomemos $q_T=1/n$. El término cruzado del cálculo siguiente se anula porque $M(\nu-\mu)=0$ y $\log(n\mu)=M^{\mathsf T}\lambda$. Por tanto

$$
 D(\nu\|\mu)+D(\mu\|q)=D(\nu\|q)=O(n^2).
$$

En particular, $\sum_T\nu_T\log(n\mu_T)=\sum_T\nu_T\log(n\nu_T)-D(\nu\|\mu)$ está acotado inferiormente por $-O(n^2)$. La suma de las partes positivas de $\log(n\mu_T)$ es a lo sumo $n\sum_T\mu_T=nb$. La cota superior de $\nu$ controla las partes positivas en la suma ponderada, y su cota inferior permite ahora controlar las negativas. Deducimos que $\sum_T|\log(n\mu_T)|=O(n^3)$.

Aplicamos (6) a $\mathbf1\pm\tau\operatorname{sgn}(\lambda)$ y denotamos las soluciones por $w^\pm$. Al restar sus cargas e intercambiar las sumas obtenemos

$$
 2\tau\sum_e|\lambda_e|
 =\sum_T(w_T^+-w_T^-)\log(n\mu_T)=O(n^2). \tag{9}
$$

**La suma en un vértice.** Escribamos $s_u=n^{-1}\sum_{v\in N(u)}|\lambda_{uv}|$. La estimación (9) da $\sum_u s_u=O(n)$, pero aún permite que un solo $s_u$ crezca con $n$. Para cada $uv\in E$, a lo sumo $(1/4+2h)n$ vértices dejan de ser vecinos en cada extremo, de modo que

$$
 k_{uv}\ge (1/2-5h)n\ge7n/16.
$$

Al sumar $|\lambda_{uw}|+|\lambda_{vw}|$ sobre $w\in L_{uv}$ obtenemos a lo sumo $n(s_u+s_v)$. Si $s_u+s_v=0$, todos los sumandos son nulos. En otro caso, a lo sumo $n/8$ sumandos superan $8(s_u+s_v)$. Quedan al menos $n/4$ opciones. Su contribución a la carga unitaria en $uv$ es al menos $\exp(\lambda_{uv}-8s_u-8s_v)/4$. Por tanto

$$
 \lambda_{uv}\le\log 4+8s_u+8s_v. \tag{10}
$$

Fijemos $u$. En las caras que contienen a $u$ sustituimos los dos potenciales incidentes por $-8s_v$ y $-8s_w$ y conservamos el potencial de la arista opuesta. Por (10) en $vw$, los pesos de comparación satisfacen

$$
 q'_{uvw}=n^{-1}\exp(\lambda_{vw}-8s_v-8s_w)\le4/n.
$$

Cada arista opuesta aparece una vez y cada $s_v$ aparece a lo sumo $n$ veces. Por (9), $\sum_{T\ni u}|\log(nq'_T)|=O(n^2)$. Si $D_u$ denota la suma restringida a estas caras, de (6) obtenemos $D_u(\nu\|q')=O(n)$.

Solo cambiaron los potenciales de las aristas incidentes en $u$. Por lo tanto, en el término cruzado solo intervienen las cargas de esas aristas, en las que $\nu$ y $\mu$ coinciden. Con $a_v=-8s_v-\lambda_{uv}$ tenemos

$$
 \sum_{T\ni u}(\nu_T-\mu_T)\log(q'_T/\mu_T)
 =\sum_{v\in N(u)} a_v\sum_{T\supset uv}(\nu_T-\mu_T)=0.
$$

Se sigue que $D_u(\nu\|\mu)+D_u(\mu\|q')=D_u(\nu\|q')$. Además $2\sum_{T\ni u}\mu_T=\deg(u)$, y lo mismo vale para $\nu$. Las estimaciones anteriores de las partes positiva y negativa dan ahora

$$
 \sum_{T\ni u}|\log(n\mu_T)|=O(n^2). \tag{11}
$$

**Cómo recuperar cada potencial.** En el enlace de $u$ los vértices son $N(u)$ y las aristas son los pares $vw$ con $uvw\in H$. Pongamos $l_v=\lambda_{uv}$. Por la primera identidad de (8), (9) y (11),

$$
 \sum_{vw\text{ en el enlace}}|l_v+l_w|
 \le\sum_{T\ni u}|\log(n\mu_T)|+\sum_e|\lambda_e|=O(n^2).
$$

Si escribimos $d_u=\deg(u)$, el grado mínimo de este enlace es al menos $d_u-(1/4+3h)n$. Dos vértices cualesquiera del enlace tienen al menos $d_u-2(1/4+3h)n\ge n/8$ vecinos comunes. Así, cada vértice pertenece a $\Omega(n^2)$ triángulos del enlace. En cada uno de esos triángulos $vwz$ tenemos

$$
 2|l_v|\le |l_v+l_w|+|l_v+l_z|+|l_w+l_z|.
$$

Sumamos sobre los triángulos y las elecciones del vértice distinguido. Cada arista del enlace aparece $O(n)$ veces a la derecha. Al dividir por la cota inferior del número de triángulos que pasan por un vértice obtenemos $\sum_v|l_v|=O(n)$. Esto da una cota uniforme para $s_u$.

Ahora (10) da $\lambda_e\le U$ para cierta constante $U>0$. A lo sumo $n$ caras contienen a $e$ y cada una tiene peso a lo sumo $\exp(\lambda_e+2U)/n$. Como los pesos suman uno, $\lambda_e\ge-2U$. Al sustituir en (8) obtenemos las cotas de los pesos. $\square$

El artículo D [14, Teorema 8.3] da un desarrollo cuadrático de la variación del óptimo fraccional al quitar las aristas de un empaquetamiento prescrito. Aquí quitaremos una reserva y un absorbedor antes de elegir el empaquetamiento. Su unión podría no admitir una partición en triángulos permitidos. Solo necesitamos una cota en un sentido, pero debe valer cualquiera que sea el conjunto disperso de aristas que quitemos.

Adaptamos el argumento del artículo B [4, Lema 4.1]. Al quitar aristas, ningún corte aumenta y el margen de grado que reservamos en la sección 2 nos permite aplicar de nuevo el Lema 2.1.

**Lema 3.2.** Supongamos que $G,H$ satisfacen (2) con $\xi=\eta=h$. Quitamos un conjunto de aristas de grado máximo $d=o(n)$ y denotamos por $J$ el grafo restante con las caras que sobreviven. Sea $b_J=|E(J)|/3$. Entonces

$$
 (S^*-b\log n)-(S_J^*-b_J\log n)\le O_\rho(nd). \tag{12}
$$

**Demostración.** Restringimos los pesos óptimos a $J$. Si una arista $uv$ sobrevive, cada cara que la contenía y se perdió tuvo que perder una arista en $u$ o en $v$. Por tanto, el vector $z$ de déficits de carga satisface $\|z\|_\infty\le2C_1d/n$. Si $z\ne0$, aplicamos el Lema 2.1 en $J$ para cubrir las dos demandas $\mathbf1\pm\tau z/\|z\|_\infty$. Restamos la segunda solución de la primera y multiplicamos por $\|z\|_\infty/(2\tau)$. Así añadimos exactamente las cargas que faltan y modificamos cada peso en $O(d/n^2)$. Si $z=0$, la corrección es nula.

Como $d=o(n)$, cada peso corregido queda entre $c_1/(2n)$ y $2C_1/n$. En este intervalo la derivada de $-x\log(nx)$ está acotada. Sobre las caras que sobreviven, la corrección cuesta $O(nd)$ en total. Cada una de las $O(n^2d)$ caras perdidas cuesta $O(1/n)$ en entropía normalizada. La entropía de los pesos corregidos es una cota inferior de $S_J^*$, lo que da (12). $\square$

Como $0\le b-b_J\le nd/6$, usaremos (12) en la forma

$$
 S_J^*-2b_J\ge S^*-2b-O_\rho(nd\log n). \tag{13}
$$

**¿Cuánto puede aumentar la entropía normalizada?** Sea $D$ el conjunto de aristas que quitamos. Extendamos un maximizador de $J$ asignando peso cero a las caras perdidas. La carga cambia en $-1$ en cada arista de $D$ y se mantiene en las demás. Por (8), la tangente a $-x\log(nx)$ en $\mu_T$ tiene pendiente $-1-\sum_{e\subset T}\lambda_e$. Como la gráfica de la función queda bajo la tangente, al sumar sobre las caras obtenemos

$$
 (S_J^*-b_J\log n)-(S^*-b\log n)
 \le \sum_{e\in D}(\lambda_e+1/3)\le (B+1/3)|D|.
$$

El término $1/3$ proviene de la disminución del peso total, $b-b_J=|D|/3$. Para esta cota basta que las demandas restantes admitan solución. En el sentido opuesto, la corrección que usamos para probar (12) sigue funcionando si $d\le\varepsilon n$ para cierto $\varepsilon=\varepsilon(\rho)>0$ suficientemente pequeño. En efecto, podemos tomar $\varepsilon\le h$ y mantener la corrección por debajo de $c_1/(2n)$ en cada cara que sobrevive. Como $|D|\le nd/2$, la variación absoluta de la entropía normalizada es $O_\rho(nd)$ en todo este intervalo.

## 4. Representación con signos de un conjunto pequeño de aristas

Sea $P$ un conjunto divisible de a lo sumo doce aristas. Buscamos un conjunto $A_P$ de aristas adicionales, de tamaño acotado, tal que tanto $A_P$ como $A_P\cup P$ admitan particiones en triángulos permitidos. En el primer paso podemos usar todos los triángulos del grafo. Denotamos por $[e]$ el vector unitario de una arista y por $[T]$ la suma de los tres vectores unitarios de un triángulo. El costo de una combinación entera de triángulos es la suma de los valores absolutos de sus coeficientes.

Damos el argumento del certificado con signos porque aquí importa la pequeña pérdida en el grado mínimo. El Lema A.1 de [6] se enuncia para grado mínimo $3n/4$. Usamos la versión cuantitativa del desarrollo que lo acompaña [7]. Bajo nuestra hipótesis de corte se simplifican las estimaciones en las vecindades comunes.

**Lema 4.1.** Sea $F$ un grafo de orden $N$ con

$$
 \delta(F)\ge(3/4-\epsilon)N,\qquad
 \operatorname{MaxCut}(F)<(1-\alpha)N^2/4,
 \qquad 0<\alpha\le1,\quad 0\le10^6\epsilon\le\alpha^2.
$$

Si $P\subseteq E(F)$ es divisible, entonces

$$
 \mathbf1_P=\sum_{i=1}^k\iota_i[T_i],\qquad
 \iota_i\in\{-1,1\},\qquad k\le16741|P|, \tag{14}
$$

donde los $T_i$ son triángulos ordinarios de $F$ y se admiten repeticiones.

**Demostración.** Escribimos $q=(1/4+\epsilon)N$. Dos vértices cualesquiera tienen una vecindad común $S$ de tamaño al menos $N-2q$, y $\delta(F[S])\ge|S|-q$. Comprobemos primero que $F[S]$ es conexo y contiene un triángulo.

Si $F[S]$ es disconexo, cada componente tiene tamaño a lo sumo $q$, pues un vértice de $S$ que queda fuera de esa componente no es adyacente a ninguno de sus vértices. Si $F[S]$ no contiene triángulos, para cada $x\in S$ elegimos un vecino $y$ en $S$ (existe porque $|S|-q>0$). Sus dos vecindades en $S$ son disjuntas y $y$ tiene allí al menos $|S|-q$ vecinos. En ambos casos cada vértice de $S$ tiene a lo sumo $q$ vecinos en $S$ y al menos $N-2q$ fuera. El corte definido por $S$ tendría tamaño al menos

$$
 (N-2q)^2=(1-4\epsilon)^2 N^2/4\ge(1-\alpha)N^2/4,
$$

en contradicción con la hipótesis. Aquí interviene la cota de corte en el certificado.

**Paridad.** Dos vértices cualesquiera de $S$ pueden unirse en $F[S]$ por un camino de longitud a lo sumo 14. En efecto, en un camino de longitud mínima las vecindades cerradas de los vértices que ocupan las posiciones $0,3,6,\ldots$ son disjuntas. Cada una tiene más de $|S|/5$ vértices, de modo que cinco de ellas ya superarían $|S|$. Conservamos la cota 14 en el cálculo del costo.

Dado un paseo cerrado $abcda$, elegimos un camino de ese tipo de $b$ a $d$ en la vecindad común de $a,c$. Para cada arista $xy$ del camino tomamos $axy$ y $cxy$. Módulo dos desaparecen las aristas del camino y las que unen sus vértices interiores con los dos vértices fijos. Quedan las cuatro aristas del borde. Si $a=c$ o $b=d$, el paseo ya es nulo módulo dos. El costo es a lo sumo 28.

Dado un paseo cerrado $v_0v_1v_2v_3v_4v_0$, elegimos un vecino común $y$ de $v_0,v_2,v_3$. Hay al menos $N-3q>0$ opciones. Módulo dos el paseo es la suma de los dos paseos de cuatro aristas

$$
 v_0v_1v_2yv_0,\qquad v_0yv_3v_4v_0
$$

y el triángulo $v_2v_3y$. Su costo módulo dos es a lo sumo $28+28+1=57$.

Fijamos un vértice $v_0$ y un paseo $\pi_v$ de dos aristas de $v_0$ a cada $v$, admitiendo el regreso a $v_0$. Para cerrar cada $uv\in P$ recorremos $\pi_u$, luego $uv$ y por último $\pi_v$ en sentido inverso. Cada $\pi_v$ aparece un número par de veces. Si aplicamos el cálculo anterior a estos paseos de cinco aristas obtenemos

$$
 \mathbf1_P=g+2U,\qquad
 \operatorname{cost}(g)\le57|P|,\qquad
 \|U\|_1\le\frac{|P|+3\cdot57|P|}{2}=86|P|, \tag{15}
$$

donde $U$ tiene coordenadas enteras. Cada triángulo tiene tres aristas. Al sumar (15) sobre las aristas obtenemos $3\mid\sum_e U_e$.

**Cómo trasladar una arista doble.** Construimos un grafo cuyos vértices son las aristas de $F$. Unimos dos aristas si son opuestas en una copia de $K_4$. Un paso de este tipo realiza

$$
 2([ab]-[cd])=[abc]+[abd]-[acd]-[bcd]. \tag{16}
$$

Comprobemos que el grafo es conexo. Para una arista $uv$ tomamos un triángulo $abc$ en la vecindad común de sus extremos. Tanto $uv,bc,ua$ como $uv,bc,va$ son caminos en el nuevo grafo. Si $x,y$ son adyacentes en la vecindad común, los pares de aristas opuestas $ux,vy$ y $vx,uy$ prolongan ambas conexiones de $x$ a $y$. Como la vecindad común es conexa, $uv$ queda conectada con todas las aristas que van de sus extremos a esa vecindad. Para dos aristas incidentes $uv,uw$ hay un vecino común $z$ de $u,v,w$, y ambas se conectan con $uz$. El grafo $F$ es conexo porque cada par de vértices tiene un vecino común.

Con $S=N_F(u)\cap N_F(v)$, el grado de $uv$ en el nuevo grafo es $e(F[S])\ge |S|(|S|-q)/2\ge N^2/20$. Hay a lo sumo $N^2/2$ vértices. Al considerar las vecindades cerradas disjuntas cada tres posiciones de un camino de longitud mínima, descartamos que esa longitud sea 30 o más. Por lo tanto, (16) representa cualquier $2([e]-[f])$ con costo a lo sumo $4\cdot29=116$.

Fijemos un triángulo $T$ con aristas $f_0,f_1,f_2$. La identidad

$$
 6[f_0]=2[T]-2([f_1]-[f_0])-2([f_2]-[f_0])
$$

tiene costo a lo sumo 234. Si escribimos $\sum_e U_e=3j$, obtenemos

$$
 2U=\sum_e U_e\,2([e]-[f_0])+6j[f_0].
$$

Como $3|j|\le\|U\|_1$, el costo es a lo sumo $(116+234/3)\|U\|_1$. Con (15) obtenemos ahora $57+194\cdot86=16741$ por arista de $P$. Al desarrollar los coeficientes llegamos a (14). $\square$

**Cómo dejar libre un vértice.** Al construir muchas de estas representaciones tendremos un conjunto $Z$ de vértices que ya usamos demasiadas veces. No podemos excluir un vértice de $Z$ si es extremo de una arista de $P$. Tomamos como $F$ el subgrafo de $G$ inducido por

$$
 (V\setminus Z)\cup V(P), \tag{17}
$$

donde $V(P)$ denota el conjunto de extremos de las aristas de $P$. Partimos de (2) con $\xi=h$, de modo que $\delta(G)\ge(3/4-h)n$. Al quitar a lo sumo $hn$ vértices quedan $N=|V(F)|\ge(1-h)n$ y $\delta(F)\ge(3/4-2h)n$. Como $N\le n$, podemos usar la cota más débil $(3/4-4h)N$ en el Lema 4.1. Todo corte de $F$ se extiende a uno de $G$ sin perder aristas. Para $h\le\rho^2/10^9$ tenemos

$$
 (1-\rho)n^2<(1-\rho/2)N^2,\qquad 10^6\cdot4h\le(\rho/2)^2.
$$

Así, el Lema 4.1 se aplica con $\alpha=\rho/2$ y $\epsilon=4h$. La eliminación de vértices en (17) se hace antes de elegir el certificado. Un vértice usado en un triángulo ordinario de (14) puede ser después extremo de varias aristas nuevas aun cuando esté fuera de $V(P)$.

## 5. Sustitución de un triángulo prohibido

En adelante usamos (2) con $\xi=\eta=h$ como antes, sujeto además a las restricciones de esta sección. Los triángulos ordinarios $abc$ y $abx$ comparten la arista $ab$. Al quitarla quedan los caminos $acb$ y $axb$. Una *bisagra* para estos caminos consta de un conjunto $B$ de aristas privadas, disjunto de los caminos, y sendas particiones de

$$
 B\cup\{ac,bc\}\qquad\text{y}\qquad B\cup\{ax,bx\}. \tag{18}
$$

La Tabla 1 presenta los dos modelos y sus particiones. En la tabla $a,b,c,x$ están fijos, $u,v,w,z$ son nuevos y cada sucesión de tres letras denota un triángulo.

| Modelo | Camino $acb$ | Camino $axb$ |
| --- | --- | --- |
| 1 | $cau, xuv, cvw, xwz, czb$ | $xau, cuv, xvw, cwz, xzb$ |
| 2 | $uac, bcv, uvw, bwz, uzx$ | $ucv, bvw, uwz, bzx, uxa$ |

**Tabla 1.** Dos particiones sobre las mismas trece aristas privadas. El segundo modelo también se usa con $a$ y $b$ intercambiados.

Las aristas privadas de la primera fila son las cinco aristas de $auvwzb$ y las ocho que unen $c,x$ con $u,v,w,z$. En la segunda fila son

$$
 bv,bw,bz,\quad ua,uc,uv,uw,uz,ux,\quad cv,vw,wz,zx.
$$

En cada columna de esa fila los cinco triángulos cubren exactamente una vez esas trece aristas y las dos del camino indicado. En ambos modelos cada una de las diez caras contiene algún vértice nuevo. Las caras de las aristas $ac,bc$ tienen terceros vértices nuevos y distintos.

Necesitamos muchas opciones para los cuatro vértices nuevos porque basta que una de las diez caras esté prohibida para descartar la elección. Delcourt y Postle [1, Lema 14.4] prueban que hay muchas bisagras. La demostración de [7] cuenta paseos de longitud cuatro y da la siguiente estimación para cuádruplas ordenadas.

Denotemos por $T(j)$ el grafo bipartito completo equilibrado de $j$ vértices y por $\overline T(j)$ su complemento. Para $N_1=\lfloor N/2\rfloor$ y $N_2=N-N_1$ los tres grafos excepcionales son

$$
 T(N_1)+T(N_2),\qquad \overline T(N_1)+T(N_2),\qquad \overline T(N_1)+\overline T(N_2),
$$

donde $+$ une los dos grafos por todas las aristas posibles entre ellos. La distancia de edición es el menor número de aristas que hay que añadir o quitar, minimizado sobre los reetiquetados.

**Proposición 5.1** [7, conteo ordenado de bisagras]. Para cada $\gamma>0$ suficientemente pequeño existe $c_0=c_0(\gamma)>0$ con la siguiente propiedad. Sea $F$ un grafo de orden $N$ suficientemente grande, grado mínimo al menos $3N/4$ y distancia de edición mayor que $\gamma N^2$ a cada grafo excepcional. Fijemos cuatro vértices distintos $a,b,c,x$, en ese orden, con

$$
 ab,ac,bc,ax,bx\in E(F).
$$

Consideremos tres configuraciones, la primera fila de la Tabla 1, la segunda y esta última con $a$ y $b$ intercambiados. Una de ellas admite al menos $c_0N^4$ cuádruplas ordenadas $(u,v,w,z)$ tales que los ocho vértices $a,b,c,x,u,v,w,z$ son distintos y las trece aristas privadas pertenecen a $F$. Se admiten aristas adicionales.

*Esbozo del conteo de [7].* Admitamos primero vértices repetidos. Sea $D=N_F(c)\cap N_F(x)$, de modo que $|D|\ge N/2$. Para la primera fila contamos los paseos $auvwz$ con $u,v,w,z\in D$ y con $z$ adyacente a $b$. Si hay pocos paseos de este tipo, el argumento de estabilidad de [7] obliga a que $|D|$ esté cerca de $N/2$ y a que $F[D]$ esté cerca de un grafo bipartito completo equilibrado o de su complemento. Para la segunda fila fijamos $u\in D\cap N_F(a)$ y contamos los paseos $cvwzx$ con $v,w,z$ en $(N_F(u)\cap N_F(b))\setminus D$. Para muchas elecciones de $u$ este conjunto contiene casi toda la otra mitad. Si hay pocos paseos, volvemos a obtener allí una de las dos estructuras anteriores. Por el grado mínimo, entre ambas mitades están presentes casi todas las aristas. Con las tolerancias de [7], la distancia de edición a uno de los tres grafos excepcionales es a lo sumo $\gamma N^2$. Así, algún modelo tiene $\Omega_\gamma(N^4)$ realizaciones. Al exigir vértices distintos perdemos a lo sumo $22N^3$ opciones, por las dieciséis posibles coincidencias con una raíz y las seis entre posiciones nuevas.

Para aplicar el conteo necesitamos $ab$, aunque ninguna partición de (18) usa esa arista. Como el conteo se refiere a triángulos ordinarios, todavía debemos comprobar que se permiten todas las caras de ambas columnas.

**Lema 5.2.** Supongamos que se cumple (2) con $\xi=\eta=h$ suficientemente pequeño en función de $\rho$. Sean $a,b,c,x$ distintos con $ab,ac,bc,ax,bx\in E$. Sea $Q$ un grafo de aristas que debemos evitar, con $\Delta Q\le hn$, y sea $Z'$ un conjunto de tamaño a lo sumo $2hn$. Para $n$ grande se puede realizar una fila de la Tabla 1, con la posibilidad del intercambio indicado, de modo que los cuatro vértices nuevos estén fuera de $Z'$, todas las aristas privadas queden fuera de $Q$ y todas las caras de ambas particiones estén permitidas.

**Demostración.** El grado mínimo de (2) puede quedar por debajo del que exige la Proposición 5.1. Para compensar la diferencia añadimos vértices. Descartaremos toda cuádrupla que use alguno de ellos.

Elegimos $\gamma\le\rho/64$ suficientemente pequeño para aplicar la Proposición 5.1. Añadimos $j_0=\lceil4hn\rceil$ vértices, todos adyacentes entre sí y a cada vértice original. Con $N=n+j_0$, el grado de un vértice original es al menos $(3/4-h)n+j_0\ge3N/4$. Un vértice nuevo tiene grado $N-1$. Como $j_0\le5hn$ para $n$ grande y $h\le\rho/4096$, todo corte tiene tamaño a lo sumo

$$
 (1-\rho)n^2/4+j_0N\le (1/4-\rho/8)N^2.
$$

Cada grafo excepcional tiene un corte de tamaño $\lfloor N^2/4\rfloor$. Si modificáramos a lo sumo $\gamma N^2$ aristas, quedarían en ese corte más aristas de las que permite la cota anterior.

Aplicamos la Proposición 5.1 al grafo ampliado y fijamos la fila y la orientación que nos da. A lo sumo $4j_0N^3$ cuádruplas ordenadas usan un vértice añadido. Para las demás elecciones consideremos una cara prescrita. Fijamos tres de las cuatro posiciones nuevas, dejando libre una posición de esa cara. Sus otros dos vértices deben formar una arista de $G$, de modo que a lo sumo $hn$ valores de la posición libre dan una cara prohibida. El mismo argumento con un extremo libre de una arista privada descarta a lo sumo $\Delta Q$ valores. Si incluimos los vértices excluidos, la pérdida total es a lo sumo

$$
 (4j_0+10hn+13\Delta Q+4|Z'|)N^3
 \le51hnN^3<c_0N^4 \tag{19}
$$

cuando $h\le c_0/4096$. Así, una misma elección sirve para ambas columnas. $\square$

### 5.1. Los tres caminos que deja cada aparición

**Lema 5.3.** Bajo (2) con $\xi=\eta=h$, sea $P\subseteq E$ divisible con $|P|\le12$. Supongamos que $|Z|\le hn$ y $\Delta Q\le hn/2$. Para $n$ suficientemente grande existe un conjunto $A_P$ de tamaño acotado, disjunto de $P\cup E(Q)$, tal que $A_P$ y $A_P\cup P$ admiten particiones en triángulos permitidos. Todo extremo de una arista de $A_P$ que esté en $Z$ pertenece a $V(P)$.

**Demostración.** Tomamos la representación con signos (14) en (17). Tratamos como apariciones distintas las de un mismo triángulo en índices diferentes. Usamos el argumento de emparejamiento de [8, Lema SC] y comprobamos que están permitidas las caras de ambas particiones y los triángulos que cierran los caminos sin pareja.

Para la aparición $i$, digamos $abc$, elegimos un vértice nuevo $x$ tal que $abx$ esté permitido. Evitamos $Z$, todos los vértices del certificado y de $P$ y los vértices auxiliares usados antes en esta pieza. Exigimos que $ax,bx$ estén sin usar y fuera de $Q$. Antes de las exclusiones hay al menos $(1/2-2h)n$ vecinos comunes de $a,b$. Las exclusiones cuestan a lo sumo $|Z|+2\Delta Q+hn+O(1)$. La constante es uniforme porque $k\le12\cdot16741$.

Aplicamos el Lema 5.2 a $a,b,c,x$. Excluimos de las cuatro posiciones nuevas los vértices recién indicados y $x$, y protegemos $P$, $Q$ y toda arista ya incorporada a $A_P$. Entre ellas están las dos aristas análogas a $ax,bx$ de cada aparición anterior. Protegemos también $ax,bx$. Estas adiciones cuestan $O(1)$ en las cotas de tamaño y de grado para toda la pieza. Si $B$ denota el conjunto de las trece aristas privadas, ponemos

$$
 B_i=B\cup\{ax,bx\}.
$$

En el estado *cerrado* usamos la columna de $axb$ de la Tabla 1. Con ella quedan cubiertas las quince aristas de $B_i$. En el estado *abierto* empezamos con la columna de $acb$ y retiramos las caras que contienen a $ac$ y a $bc$. Las llamamos $acy$ y $bcz'$, respectivamente. Las tres caras restantes cubren nueve aristas de $B_i$ y dejan exactamente los caminos

$$
 axb,\qquad ayc,\qquad bz'c. \tag{20}
$$

La Figura 1 muestra los tres caminos. Cada uno puede cerrarse con la arista correspondiente de $abc$. Los dos últimos cierres son las caras que acabamos de quitar. El primero es $abx$, que comprobamos que estaba permitido al elegir $x$.

![Tres caminos abiertos y las tres aristas que pueden cerrarlos](figures/paths.png)

**Figura 1.** Las seis aristas de trazo continuo quedan sin cubrir en el estado abierto. Cada arista discontinua identifica un camino. En la partición final solo un camino sin pareja usa su arista discontinua.

### 5.2. Emparejamiento en cada arista

Fijemos una arista $uv$ del certificado. Sean $j_+$ y $j_-$ los números de apariciones positivas y negativas de esa arista. Al leer (14) en la coordenada de $uv$ obtenemos

$$
 j_+-j_-=\mathbf1_P(uv).
$$

Toda arista de $P$ debe aparecer en (14), pues su coordenada es uno. Emparejamos los $j_-$ caminos negativos con otros tantos caminos positivos distintos en $uv$. Por ejemplo, si $j_+=3$ y $j_-=2$, obtenemos dos pares y sobra un camino positivo. En este caso $uv$ pertenece a $P$. Si $uv$ está fuera de $P$, todos los caminos en $uv$ quedan emparejados.

Los dos caminos de cada par tienen vértices interiores distintos porque sus apariciones usaron vértices auxiliares diferentes. La arista $uv$ está en $G$ y los caminos aportan las otras cuatro aristas que requiere el Lema 5.2. Para la nueva bisagra volvemos a proteger $P$, $Q$ y todas las aristas ya incorporadas a $A_P$, incluidos ambos caminos. Como antes, al elegir los cuatro vértices nuevos evitamos $Z$, los vértices del certificado y de $P$ y todos los vértices auxiliares ya usados. Las trece aristas nuevas admiten una partición junto con cualquiera de los dos caminos. La Tabla 2 muestra las elecciones para toda la pieza.

| Uso | Partición de $A_P$ | Partición de $A_P\cup P$ |
| --- | --- | --- |
| Apariciones positivas | Cerradas | Abiertas |
| Apariciones negativas | Abiertas | Cerradas |
| Bisagra de cada par | Cubre el camino negativo | Cubre el camino positivo |
| Camino positivo sin pareja | Cubierto en su bloque cerrado | Se cierra con su arista de $P$ |

**Tabla 2.** Ambas elecciones usan las mismas aristas privadas. En la columna derecha la última fila da cuenta de cada arista de $P$ exactamente una vez.

Sea $A_P$ la unión de todos los $B_i$ y las aristas privadas de las bisagras de los pares. En la partición de $A_P$ cada camino abierto procede de una aparición negativa y lo cubre la bisagra de su par. En la partición de $A_P\cup P$ todos los caminos abiertos son positivos. Las mismas bisagras cubren los que tienen pareja y los restantes se cierran por (20). Ninguna de las dos particiones requiere un triángulo $T_i$ de la representación con signos.

Con $k_-$ apariciones negativas hay $3k_-$ pares. Por tanto, $|A_P|=15k+39k_-\le54k$. Toda arista privada tiene un extremo nuevo. Los demás extremos son nuevos o pertenecen al certificado. Por (17), los únicos vértices de $Z$ que pueden aparecer son extremos de aristas de $P$. $\square$

**El costo de una aparición negativa.** ¿Cuánto influye la elección de la representación con signos en el tamaño de la pieza? Sumemos (14) sobre las aristas. Cada triángulo positivo aporta tres y cada triángulo negativo resta tres. Por tanto, $|P|=3(k-2k_-)$. Al sustituir en el conteo anterior obtenemos

$$
 |A_P|=5|P|+69k_-=\frac{69k-13|P|}{2}.
$$

Supongamos, por ejemplo, que un mismo triángulo aparece una vez con cada signo. Podemos suprimir ambas apariciones sin alterar (14). Al construir la pieza a partir de la representación más corta, ahorramos dos bloques de quince aristas y tres bisagras de trece aristas cada una. El ahorro es de exactamente $69$ aristas, aunque elijamos de nuevo todas las bisagras. En general, por (14), $|A_P|\le577558|P|$.

### 5.3. El retículo de los triángulos permitidos

Las dos columnas de la Tabla 1 explican por qué aquí desaparece la condición adicional del artículo B. Sea $L_H$ el retículo generado por los vectores de los triángulos permitidos. Denotemos por $B(G)$ el conjunto de vectores $f\in\mathbb Z^E$ cuya suma en cada vértice es par y cuya suma total es divisible por tres.

**Corolario 5.4.** Bajo (2), si $\xi,\eta$ son suficientemente pequeños en función de $\rho$ y $n$ es suficientemente grande, se cumple $L_H=B(G)$. Todo $f\in B(G)$ admite una representación con signos mediante triángulos permitidos de coste a lo sumo $184151\|f\|_1$.

**Demostración.** Cada columna permitida pertenece a $B(G)$. Para probar la otra inclusión, tomemos un triángulo ordinario $abc$. Elijamos $x\ne c$ de modo que $abx$ esté permitido. Hay al menos $(1/2-2\xi-\eta)n$ opciones permitidas antes de excluir a $c$. Aplicamos el Lema 5.2 sin excluir aristas ni vértices. Sean $\mathcal P_c,\mathcal P_x$ las dos columnas de la fila elegida en la Tabla 1. Al restarlas se cancelan las trece aristas privadas y obtenemos

$$
 [abc]=[abx]+\sum_{T\in\mathcal P_c}[T]-\sum_{T\in\mathcal P_x}[T].
$$

Por tanto, cada columna ordinaria se expresa mediante a lo sumo once columnas permitidas, seis con signo positivo y cinco con signo negativo.

Para aplicar la demostración del Lema 4.1 a un vector entero, tomamos el recorrido de cinco aristas correspondiente a $e$ con coeficiente $f_e$. Los recorridos de dos aristas se cancelan módulo dos porque la suma en cada vértice es par. Corregir la paridad cuesta a lo sumo $57\|f\|_1$. En (15) tenemos ahora $f=g+2U$, con $\|U\|_1\le86\|f\|_1$ y $3\mid\sum_e U_e$. El argumento para las aristas dobles se aplica sin cambios. Al tomar $\alpha=\rho/2$ como en (17), el coste en triángulos ordinarios es a lo sumo $16741\|f\|_1$. La sustitución multiplica ese coste a lo sumo por once. Si un triángulo permitido aparece varias veces, la desigualdad triangular garantiza que al sumar sus coeficientes el coste no aumenta. $\square$

Una representación con signos puede repetir un triángulo o asignarle un coeficiente negativo. La Proposición 1.2 exige una partición para cada resto y las mismas aristas auxiliares para todos ellos. A continuación construimos esas aristas.

## 6. Un mismo absorbedor para todos los restos divisibles

**Demostración de la Proposición 1.2.** Partimos de un catálogo de triángulos ordinarios en $K_n$. El catálogo determina qué piezas usar para un $R$ dado. Algunas de sus aristas pueden faltar en $G$. Incluso un triángulo del catálogo presente en $G$ podría estar prohibido.

Pongamos $D_0=\lceil2n^{1-\zeta}\rceil$. Aplicamos el teorema del omniabsorbedor refinado de Delcourt y Postle [9, Teorema 1.7] con $q=3,r=2$ a $X$ en el grafo completo. Para $n$ grande el grado mínimo $n-1$ cumple la hipótesis, $D_0=o(n)$ y $\sqrt n\log n\le D_0$. Obtenemos una base $B_0$ disjunta de $X$ con $\Delta B_0=O(D_0)$ y una familia $\mathcal C$ de triángulos ordinarios sobre $B_0\cup X$. Cada arista aparece en a lo sumo una cantidad constante $M_0$ de elementos de $\mathcal C$. Para todo $R\subseteq X$ divisible hay una subfamilia que forma una partición de $B_0\cup R$. En particular,

$$
 3|\mathcal C|\le M_0(|B_0|+|X|)=O(nD_0). \tag{21}
$$

**Sustitución de aristas de la base por caminos.** Conservamos cada arista de $X$. Para toda $uv\in B_0$, esté o no en $G$, elegimos en $G$ un camino

$$
 u\,x_1\,x_2\,x_3\,v
$$

de longitud cuatro. Cada vez que aparece $uv$ usamos el mismo camino. Los caminos deben evitar las aristas de $X$ y no compartir aristas entre sí. En cada triángulo del catálogo, los interiores de sus caminos deben evitar además los tres vértices del triángulo y ser disjuntos entre sí.

Para ver que podemos elegirlos, dejamos de usar un vértice como vértice interior cuando ya lo hemos usado $\lceil LD_0\rceil$ veces. A lo sumo $3|B_0|/\lceil LD_0\rceil=O(n/L)$ vértices han alcanzado ese límite. El grado máximo de las aristas ocupadas, incluidas las de $X$, es a lo sumo

$$
 \Delta X+\Delta B_0+2\lceil LD_0\rceil=O(D_0).
$$

Los tres términos cuentan, respectivamente, las aristas de la reserva y las contribuciones de los extremos e interiores de los caminos. Para $uv$, las restricciones impuestas por los triángulos que contienen esa arista excluyen solo $O(M_0)$ vértices adicionales. Elegimos primero $x_2$, luego $x_1$ vecino común de $u,x_2$ y por último $x_3$ vecino común de $x_2,v$, evitando los vértices ya elegidos para este camino. Cada vecindad común tiene tamaño al menos $(1/2-2h)n$. Al excluir los vecinos unidos por aristas ocupadas perdemos otras $O(D_0)$ opciones. Tomamos $L$ grande y después $n$ grande. Las tres elecciones son posibles.

Si un triángulo del catálogo tiene $j$ aristas en $B_0$, la sustitución da un ciclo simple de longitud $3+3j$. Por lo tanto, las longitudes posibles son

$$
 3,\quad 6,\quad 9,\quad 12.
$$

La Figura 2 muestra las cuatro posibilidades. En cada caso el ciclo es divisible. Sea $U$ la unión de $X$ y todos los caminos. Tenemos $\Delta U=O(D_0)$. Cada arista de $U$ pertenece a lo sumo a $M_0$ ciclos del catálogo, contando incluso los que no se eligen para un $R$ dado. En consecuencia, cada vértice pertenece a lo sumo a $M_0\Delta U/2$ ciclos.

![Cuatro longitudes posibles de los ciclos tras sustituir las aristas de la base](figures/cycles.png)

**Figura 2.** Sustituciones en un triángulo del catálogo. Cada lado discontinuo es una arista de $X$ que se conserva en el ciclo. Cada camino de trazo continuo sustituye una arista de la base y tiene tres vértices interiores. Los números indican las longitudes de los ciclos.

**Colocación de las piezas.** Aplicamos el Lema 5.3 sucesivamente a cada ciclo $P$. Protegemos todas las aristas de $U$ y las aristas privadas de las piezas anteriores. Ahora debemos proteger también los vértices que aparecen con frecuencia en los certificados. Cada ciclo tiene a lo sumo doce aristas. Por la sección 5.2, podemos tomar $B_*=12\cdot577558$ como cota del número de aristas privadas de una pieza. Tomemos $C_*$ con $|\mathcal C|\le C_*nD_0$. Contamos un uso de $v$ cada vez que $v$ es extremo de una arista privada de una pieza cuyo ciclo no pasa por $v$. Contamos una sola vez por pieza. Incluimos $v$ en $Z$ al cabo de $\lceil L'D_0\rceil$ usos. En cada etapa

$$
 |Z|\le\frac{2B_*C_*nD_0}{\lceil L'D_0\rceil}\le hn
$$

para cierta constante $L'$. Un vértice de $Z$ puede tener que seguir apareciendo en sus propios ciclos. La última afirmación del Lema 5.3 impide volver a usarlo fuera de ellos. Así, el grafo $Q$ de aristas protegidas satisface

$$
 \Delta Q\le\Delta U+B_*\bigl(M_0\Delta U/2+\lceil L'D_0\rceil\bigr)
 =O(D_0)\le hn/2
$$

para $n$ grande. Esto verifica las hipótesis para el paso siguiente, empezando con $Q=U$.

**Elección de la partición.** Formamos $A$ con todas las aristas de los caminos y todas las aristas privadas, dejando fuera $X$. La estimación de grado anterior prueba (5). Dado $R\subseteq X$ divisible, elegimos una subfamilia que forma una partición de $B_0\cup R$. Cada arista de la base pertenece a un único triángulo elegido. Como su camino es el mismo en todos los triángulos que la contienen, los ciclos elegidos forman una partición de las aristas de los caminos junto con $R$. En cada ciclo elegido usamos la partición de $A_P\cup P$. En cada uno de los demás usamos la de $A_P$. En ambos casos se usa cada arista privada exactamente una vez, aun si dos triángulos del catálogo comparten un camino. Así obtenemos la partición buscada de $A\cup R$. $\square$

Dejamos constancia del orden de las elecciones. Primero fijamos $\rho$ suficientemente pequeño para aplicar [1, Teorema 2.6] con $\rho/2$. Elegimos $\varepsilon,C_0,\ell,\kappa,C_2$ como en la sección 2 y $\gamma,c_0$ según la Proposición 5.1. Todas las restricciones sobre $h$ se cumplen si

$$
 0<h\le\min\left\{\frac1{4096},\frac{\varepsilon}4,
 \frac{\kappa}{4C_2},\frac{\rho^2}{10^9},\frac{\rho}{4096},
 \frac{c_0}{4096}\right\}.
$$

Para este $h$ podemos fijar entonces las cotas del número de usos. La elección de $h$ es independiente de los exponentes del argumento de conteo.

## 7. Exposición de una descomposición uniforme

**Demostración de (3).** Si $\mathcal D$ es vacío no hay nada que probar. En caso contrario elegimos $F$ uniformemente en $\mathcal D$. Por los potenciales de las aristas en (8),

$$
 \sum_{T\in F}\log(n\mu_T)=\sum_e\lambda_e
 =\sum_{T\in H}\mu_T\log(n\mu_T).
$$

La primera suma tiene $b$ términos y la masa de la última es $b$. Al quitar $b\log n$ obtenemos

$$
 -\sum_{T\in F}\log\mu_T=S^*. \tag{22}
$$

En particular, el lado izquierdo es el mismo para toda partición.

Usamos la exposición por prioridades de [4, sección 3], que sigue el argumento de entropía de Linial y Luria [10] para sistemas de ternas de Steiner. Asignamos a las aristas prioridades independientes y uniformes en $[0,1]$, con independencia de $F$. Recorremos las aristas en orden decreciente de prioridad. Si la arista actual $uv$ pertenece a un bloque ya revelado, no aporta entropía condicional. En caso contrario revelamos su bloque.

Justo antes de revelar el bloque de $uv$, las candidatas son las caras que contienen a $uv$ y cuyas tres aristas están sin cubrir. Sea $W_{uv}$ su peso total según $\mu$. Al comparar la distribución condicional con $\mu_T/W_{uv}$ sobre estas candidatas acotamos su entropía por la esperanza condicional de $-\log\mu_T+\log W_{uv}$. Por la regla de la cadena y (22), queda sumar las contribuciones esperadas de $\log W_{uv}$.

Fijemos la partición y demos a la arista actual $uv$ prioridad $p$. La probabilidad de que revele su bloque $uvx$ es $p^2$. Consideremos otra candidata $uvw$. Las dos aristas $uw,vw$ pertenecen a bloques distintos de la partición fija, pues un bloque que contuviera ambas contendría también a $uv$. Ninguno de los dos bloques es $uvx$. Las seis prioridades de esos dos bloques deben ser menores que $p$ para que $uvw$ esté disponible. Estas comparaciones son independientes de las dos que hicieron que $uv$ revelara su bloque. Dado que $uv$ revela su bloque, $uvx$ aporta $\mu_{uvx}$ con certeza. Cada alternativa aporta su peso con probabilidad $p^6$. Como $\sum_{w\in L_{uv}}\mu_{uvw}=1$, la media condicional de $W_{uv}$ es

$$
 \mu_{uvx}+p^6(1-\mu_{uvx})\le C_1/n+p^6.
$$

Este cálculo solo usa la linealidad de la esperanza, pues las comparaciones de prioridades para distintas alternativas pueden tener elementos en común.

Por la desigualdad de Jensen, con $c_n=\sqrt{C_1/n}$,

$$
 \log|\mathcal D|\le S^*+m I(c_n),\qquad
 I(c_n)=\int_0^1 p^2\log(p^6+c_n^2)\,dp .
$$

Al sustituir $u=p^3$ e integrar por partes obtenemos

$$
 3I(c_n)=\int_0^1\log(u^2+c_n^2)\,du
 =\log(1+c_n^2)-2+2c_n\arctan(1/c_n)\le -2+\pi c_n.
$$

Para la desigualdad observemos que la función $x\mapsto2x\arctan x-\log(1+x^2)$ se anula en cero y su derivada es $2\arctan x$. Como $m\le n^2/2$, el error es a lo sumo $\pi m c_n/3=O_\rho(n^{3/2})$. Al tomar exponenciales obtenemos (3). $\square$

## 8. El empaquetamiento en las aristas restantes

Supongamos ahora que $E$ es divisible. Completaremos una familia de empaquetamientos ordenados cuya probabilidad total es al menos un medio. Un empaquetamiento es una familia de triángulos permitidos que no comparten aristas. El orden solo importará hasta que contemos las maneras de completarlos.

Elegimos los exponentes en el siguiente orden. Tomamos $2s<a<1/12$ y $s<\zeta<a/2$. Como $6a<1/2$, podemos tomar $\delta,\beta>0$ suficientemente pequeño para que

$$
 a<\chi<1/2-(5+\delta)a-\beta \tag{23}
$$

para cierto $\chi$. En las estimaciones de las cargas usaremos $\chi>a$. Para cubrir las aristas que queden al final usaremos $a>2\zeta$.

**Elección de la reserva.** Incluimos cada arista en $X$ de manera independiente con probabilidad $n^{-\zeta}$. Para cada $uv\in E$, las distintas elecciones de $w\in L_{uv}$ usan pares disjuntos de aristas $uw,vw$. El número de elecciones que sirven tiene distribución binomial de media al menos $(7/16)n^{1-2\zeta}$. En cada vértice el grado esperado en $X$ es a lo sumo $n^{1-\zeta}$. Las cotas de Chernoff y la cota de la unión sobre los vértices y las aristas dan una elección con

$$
 \Delta X\le2n^{1-\zeta},\qquad
 |\{w\in L_{uv}:uw,vw\in X\}|\ge n^{1-2\zeta}/4
 \quad(uv\in E). \tag{24}
$$

Fijamos este $X$ y tomamos $A$ de la Proposición 1.2. Sea $J=G-(X\cup A)$ con las caras que sobreviven. El conjunto de aristas que quitamos tiene grado máximo $O(n^{1-\zeta})$. Así, el Lema 3.1 se aplica a $J$ y (13) da

$$
 S_J^*-2b_J\ge S^*-2b-O(n^{2-\zeta}\log n). \tag{25}
$$

Denotemos por $\psi$ el maximizador en $J$. Tenemos $b_J=\Theta(n^2)$, aunque $b_J$ puede no ser entero.

### 8.1. Evolución de las cargas

Después de $i$ pasos una cara está disponible si todas sus aristas están libres. Denotemos por $Z_i$ la suma de $\psi_T$ sobre las caras disponibles. Elegimos una cara disponible $T$ con probabilidad $\psi_T/Z_i$ y quitamos sus tres aristas. Ponemos

$$
 t=\lfloor b_J(1-n^{-a})\rfloor,\qquad m_i=b_J-i,\qquad
 \varphi_i=m_i/b_J,\qquad k_i=\varphi_i^2.
$$

Hay $3m_i$ aristas libres. Las otras dos aristas de cada cara candidata sugieren que en una arista libre queda una carga de $k_i$. Damos las estimaciones de [4, sección 4] para precisar qué propiedades de $J$ intervienen.

**Lema 8.1.** Con probabilidad al menos $1/2$ para $n$ grande, el proceso llega al paso $t$ y satisface

$$
 Z_i=b_J\varphi_i^3(1+O(n^{-\chi}))\quad(0\le i<t),\qquad
 \Delta J_t=O(n^{1-a}), \tag{26}
$$

donde $J_t$ es el grafo de las aristas libres después de $t$ elecciones.

**Demostración.** Sea $d_e$ la suma actual de los pesos en una arista libre $e$ y sea $y_e=d_e/k_i-1$. Dejamos fijo el valor de $y_e$ en cuanto se cubre $e$. Denotemos por $U_i$ la máxima desviación en valor absoluto, incluidos los valores que quedaron fijos. Inicialmente $U_0=0$. Detenemos el proceso en el primer estado en que $U_i>\gamma_0$ o no hay caras disponibles, donde $\gamma_0\in(0,1/2)$ es una constante pequeña. En cualquier estado activo, si $\bar y$ es la media sobre las aristas libres, tenemos

$$
 3Z_i=\sum_{e\text{ libre}} d_e=3m_i k_i(1+\bar y). \tag{27}
$$

**Un paso en una arista libre.** En este cálculo todas las esperanzas se condicionan a la historia del proceso hasta el paso $i$. Pongamos $u=d_e$, $k=k_i$, $r_i=1/m_i$, $R_i=(1-r_i)^{-2}$ y $Q_e=u/Z_i$. Para los triángulos disponibles de aristas $e,f,g$ escribimos

$$
 \theta_e=\frac1u\sum_{T\ni e}\psi_T(y_f+y_g),\qquad
 w_e=\frac1u\sum_{T\ni e}\psi_T^2.
$$

Sea $L_e$ la carga que se pierde si $e$ sobrevive, y pongamos $L_e=0$ si se cubre $e$. Una cara que contiene a $f$ o a $g$ solo puede cubrir a $e$ si es el propio $T$. La misma cara $T$ es la única elección que se cuenta tanto en $f$ como en $g$. Al excluirla de cada suma obtenemos

$$
 \mathbb E_i L_e
 =\frac1{Z_i}\sum_{T\ni e}\psi_T(d_f+d_g-2\psi_T)
 =\frac{uk}{Z_i}(2+\theta_e-2w_e/k).
$$

Si la arista sobrevive, dividimos la nueva carga por $k/R_i$. Si queda cubierta, el incremento es cero. Por tanto

$$
 \mathbb E_i\Delta y_e=(R_i-1)(1+y_e)(1-Q_e)-R_i\mathbb E_i L_e/k .
$$

Al usar (27) y $R_i-1=R_i(2r_i-r_i^2)$ se cancelan los términos constantes de primer orden y obtenemos

$$
 \frac{\mathbb E_i\Delta y_e}{R_i(1+y_e)}
 =\frac{r_i(2\bar y-\theta_e)}{1+\bar y}
  +\frac{2r_i w_e}{k(1+\bar y)}-r_i^2-(2r_i-r_i^2)Q_e.
$$

Tenemos $|2\bar y-\theta_e|\le4U_i$, $w_e\le C_1/n$ y $Q_e=O(r_i)$. Elegimos $\gamma_0$ suficientemente pequeño y luego $n$ suficientemente grande para que $4R_i(1+\gamma_0)/(1-\gamma_0)\le4+\delta$ en todo el proceso. Se sigue que

$$
 |\mathbb E_i\Delta y_e|\le(4+\delta)U_i/m_i+
 O\left(\frac1{nm_i k_i}+\frac1{m_i^2}\right). \tag{28}
$$

**Acumulación de los errores.** Cada triángulo elegido elimina a lo sumo tres candidatas en una arista $e$ que sobrevive, pues dos aristas determinan a lo sumo un triángulo. Así, $0\le L_e\le3C_1/n$ y $\mathbb E_i L_e^2\le(3C_1/n)\mathbb E_i L_e$. El segundo momento condicional del incremento es $O(m_i^{-2}+(nm_i k_i)^{-1})$. En efecto, cuando la arista sobrevive, el valor absoluto del incremento es $O(r_i+L_e/k_i)$ y $\mathbb E_i L_e=O(k_i/m_i)$. Después de la parada hacemos nulos todos los incrementos.

Restamos las medias condicionales para obtener diferencias de martingala. Como $m_t\ge b_J n^{-a}$,

$$
 \sum_{i<t}m_i^{-2}=O(n^{-2+a}),\qquad
 \sum_{i<t}(nm_i k_i)^{-1}
 =\frac{b_J^2}n\sum_{i<t}m_i^{-3}=O(n^{-1+2a}).
$$

La varianza predecible es $O(n^{-1+2a})$ y la misma cota vale para los saltos, por $r_i+1/(nk_i)=O(n^{-1+2a})$. Con $v_n=n^{-1/2+a+\beta}$, la desigualdad de Freedman [11] acota la probabilidad de que una martingala supere $v_n$ en valor absoluto en algún instante hasta $t$ por $2\exp(-\Omega(n^{2\beta}))$. Tomamos la unión sobre a lo sumo $n^2$ aristas.

La suma de los restos de (28) es $o(v_n)$. Cuando las cotas se cumplen simultáneamente, para todo $j\le t$,

$$
 U_j\le2v_n+(4+\delta)\sum_{i<j}U_i/m_i
 \le 2v_n\prod_{i<j}(1+(4+\delta)/m_i)
 =O(v_n n^{(4+\delta)a}).
$$

La segunda desigualdad se obtiene por inducción y la última estimación usa $\sum_{i<t}1/m_i\le a\log n+O(1)$. Por (23) esto es $o(n^{-\chi})$. No puede alcanzarse la condición de parada, pues la cota también vale en el primer estado de parada y, si las cargas de las aristas libres son positivas, hay alguna cara disponible. De (27) obtenemos la primera afirmación de (26).

### 8.2. Evolución del grado de un vértice

Sea $l_i$ el número de aristas libres en un vértice fijo. Detenemos este cálculo si $U_i>n^{-\chi}$ o si se detiene el proceso. Cada elección que pasa por el vértice quita dos de sus aristas, y al sumar las cargas de esas aristas contamos dos veces la elección. En un paso activo

$$
 \mathbb E_i(l_i-l_{i+1})
 =\frac{\sum_{e\text{ libre en el vértice}}d_e}{Z_i}
 =\frac{l_i}{m_i}+O(n^{1-\chi}/m_i).
$$

La disminución es cero o dos, de modo que su segundo momento condicional es el doble de su media. Al restar las medias condicionales obtenemos una martingala detenida con saltos acotados y varianza predecible $O(n\log n)$. Para $0<\omega<1/2-a$, una nueva aplicación de la desigualdad de Freedman muestra que con probabilidad que tiende a uno las fluctuaciones máximas en valor absoluto son a lo sumo $n^{1/2+\omega}$ en todos los vértices.

Cuando se cumplen las cotas de las cargas nunca se llega a la parada adicional. En la recurrencia para $l_i$ el valor anterior se multiplica por $1-1/m_i=m_{i+1}/m_i$. El aporte del valor inicial es por tanto $l_0m_t/b_J=O(n^{1-a})$. Los errores de la deriva aportan $O(n^{1-\chi}\log n)$. Los incrementos centrados tienen pesos $m_t/m_{i+1}$ que crecen hasta uno. Por sumación por partes, el valor absoluto de su suma ponderada es a lo sumo el doble del máximo de los valores absolutos de las sumas parciales. Ambos errores son $o(n^{1-a})$. La probabilidad de que ocurran a la vez ambos sucesos tiende a uno, lo que da la cota inferior anunciada de $1/2$. $\square$

## 9. Cómo completar y contar los empaquetamientos

Llamamos bueno a un empaquetamiento ordenado si llega al paso $t$ con las cotas de (26). Para completarlo cubrimos primero cada arista de $J_t$ con dos lados de $X$. Para aristas distintas, los conjuntos de terceros vértices posibles pueden intersecarse.

**Lema 9.1** [4, Lema 5.1]. Supongamos que para cada arista de un grafo de grado máximo $D>0$ hay al menos $K\ge32D$ elecciones de un tercer vértice que forma un triángulo permitido cuyos otros dos lados pertenecen a una reserva disjunta en aristas del grafo. Podemos hacer todas las elecciones sin repetir ninguna arista de la reserva.

**Demostración.** Elegimos para cada arista un tercer vértice de manera independiente y uniforme. Sea $p_{ef}$ la probabilidad de un conflicto entre las elecciones para dos aristas distintas $e,f$. Condicionemos a que se elige $w$ para $e=uv$. Una arista $f$ que comparte un extremo con $e$ solo puede causar un conflicto si elige $w$. Hay a lo sumo $2D$ aristas de ese tipo. Una arista $f$ disjunta solo puede causar un conflicto si contiene a $w$ y elige $u$ o $v$. Hay a lo sumo $D$ aristas de ese tipo. Por tanto

$$
 \sum_{f\ne e}p_{ef}\le 2D/K+2D/K=4D/K .
$$

Aplicamos el lema local asimétrico de Lovász [12] con variables $2p_{ef}$ para los sucesos de conflicto de probabilidad positiva. Dos sucesos son vecinos si comparten la elección de una arista. Para el suceso indexado por $e,f$ la suma de las variables vecinas es a lo sumo $16D/K\le1/2$. El producto de sus complementos es al menos $1/2$, como se requería. $\square$

**Demostración de (4).** Por (24) tenemos al menos $n^{1-2\zeta}/4$ elecciones por cada arista restante. Esta cantidad supera $32\Delta J_t$ para $n$ grande por (26) y $2\zeta<a$. Aplicamos el Lema 9.1, sin añadir caras si $J_t$ es vacío. Sea $Y$ el conjunto de aristas de la reserva que usamos y pongamos $R=X\setminus Y$. Al quitar el empaquetamiento y los triángulos que acabamos de elegir queda

$$
 A\cup R.
$$

Quitar triángulos conserva la divisibilidad. Además $A$ es divisible, pues la Proposición 1.2 da una partición de ese conjunto cuando el resto es vacío. Como $A$ y $R$ son disjuntos, $|R|=|A\cup R|-|A|$ es múltiplo de tres y $\deg_R(v)=\deg_{A\cup R}(v)-\deg_A(v)$ es par para todo $v$. Así, $R$ es divisible y la Proposición 1.2 da una partición de $A\cup R$.

**Recuperación del empaquetamiento.** Fijamos una manera de completar cada empaquetamiento ordenado bueno. Dada la partición resultante, conservamos solo las caras cuyas tres aristas están en $J$. Son exactamente las caras del empaquetamiento, pues cada triángulo añadido para cubrir una arista restante usa dos aristas de $X$ y la última partición solo usa aristas de $A\cup X$. Por lo tanto, a cada partición le corresponden a lo sumo $t!$ empaquetamientos ordenados.

Dado un empaquetamiento ordenado $\pi=(T_1,\ldots,T_t)$, denotemos por $P_\pi$ su conjunto de caras. Su probabilidad satisface

$$
 -\log\Pr(\pi)=-\sum_{T\in P_\pi}\log\psi_T+\sum_{i<t}\log Z_i. \tag{29}
$$

Sean $\lambda^J$ los potenciales en $J$. Al sumar (8) sobre las aristas cubiertas y comparar con las cargas fraccionales unitarias obtenemos la identidad exacta

$$
 -\sum_{T\in P_\pi}\log\psi_T-S_J^*
 =-(b_J-t)\log n+\sum_{e\in E(J_t)}\lambda^J_e.
$$

Quedan $3(b_J-t)=O(n^{2-a})$ aristas libres. Por tanto, el primer término a la derecha de (29) es $S_J^*+O(n^{2-a}\log n)$. Para un empaquetamiento bueno, el otro término es

$$
 t\log b_J+3\sum_{i<t}\log(1-i/b_J)+O(tn^{-\chi}).
$$

Para evaluar la suma comparamos los rectángulos de extremos izquierdos con la integral de $\log(1-x)$ en $[0,t/b_J]$. El error en la suma es a lo sumo $|\log(1-t/b_J)|$. La integral desde $t/b_J$ hasta uno cuesta $O(n^{-a}\log n)$ y la integral completa vale $-1$. Por tanto

$$
 \sum_{i<t}\log(1-i/b_J)=-b_J+O(n^{2-a}\log n).
$$

La fórmula de Stirling da

$$
 t\log b_J-\log(t!)=t+t\log(b_J/t)+O(\log n)=b_J+O(n^{2-a}).
$$

Las tres copias de la integral aportan $-3b_J$. Al restar $\log(t!)$ de $t\log b_J$ obtenemos como término principal $b_J$. Recuperamos la corrección de dos unidades por bloque de la sección 7.

Los empaquetamientos buenos reúnen una probabilidad de al menos $1/2$. Al dividir esta masa por la mayor de sus probabilidades y luego por $t!$ obtenemos

$$
 \begin{aligned}
 \log|\mathcal D|
 &\ge S_J^*-2b_J-O(n^{2-a}\log n)\\
 &\ge S^*-2b-O(n^{2-\zeta}\log n),
 \end{aligned}
$$

donde la segunda línea usa (25). Como $s<\zeta$, el último error es $O_{\rho,s}(n^{2-s})$. Al tomar logaritmos, la cota superior (3) solo aporta $O_\rho(n^{3/2})$. Como de $s<1/24$ se sigue que $3/2<2-s$, ambos errores caben en (4). $\square$

## Formalización

El suplemento formal usa Lean 4.35.0-rc3 y Mathlib en la revisión `c55e6e786f49`. Su punto de entrada es `PaperE.lean`. Comprende la Proposición 1.2 y ambas estimaciones del Teorema 1.1. Incluye las demostraciones del resultado de estabilidad fraccional que se usa en la sección 2, del conteo ordenado de la Proposición 5.1 y del catálogo del grafo completo de la sección 6. El índice de correspondencia identifica cada enunciado y su fuente.

La estimación bilateral que sigue a (13) se deduce de `cut_sparse_deletion_normalized_entropy_stability` en `Cut.lean` (línea 547), mientras que `PaperE.lemma_3_2` enuncia solo la cota unilateral.

El enunciado formal del Teorema 1.1 fija $\xi=\eta$ y la constante de (3) antes de elegir $s$. La constante de (4) puede depender de $s$. Para el Corolario 5.4, el suplemento verifica tanto la sustitución por a lo sumo once columnas como la cota del coste para vectores enteros arbitrarios.

Lean compiló los 682 módulos. Las 72 declaraciones auditadas en el punto de entrada dependen únicamente de `propext`, `Classical.choice` y `Quot.sound`. El suplemento contiene un enunciado en Lean para cada uno de los doce resultados numerados. También demuestra los dos ejemplos de cinco partes de la sección 1, construye ambas familias para órdenes comunes arbitrariamente grandes y aplica el Teorema 1.1 a las dos.

## Agradecimientos

El autor agradece profundamente a su esposa María Paz y a sus hijos Lucas, Juan Cristóbal, Francisca, Raimundo y Benjamín su amor, paciencia y apoyo.

## Uso de inteligencia artificial y herramientas computacionales

El autor usó ChatGPT y Codex (OpenAI) para explorar y comprobar argumentos, desarrollar la formalización en Lean y preparar el manuscrito. También usó Claude (Anthropic) y Gemini (Google) para revisar los resultados matemáticos y el manuscrito.

El suplemento formal usa Lean y Mathlib. Mediante cálculos finitos se comprobaron las dos particiones de la construcción con bisagras en ciclos de longitudes 3, 6, 9 y 12.

El autor asume la responsabilidad por los argumentos, las citas, el código y la exposición. Ningún sistema de IA figura como autor.

## Referencias

[1] M. Delcourt and L. Postle. *A proof of Nash–Williams' conjecture*. arXiv:2606.11178v1 (2026). <https://arxiv.org/abs/2606.11178v1>

[2] M. Delcourt, T. Lesgourgues, and L. Postle. *Triangle decompositions of two-dimensional simplicial complexes*. arXiv:2611.28360v1 (2026). <https://arxiv.org/abs/2611.28360v1>

[3] J. P. Traverso Gianini. *Integral triangle decompositions in dense simplicial complexes*. Paper A, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24611003>

[4] J. P. Traverso Gianini. *Maximum-entropy enumeration of triangle decompositions in dense simplicial complexes*. Paper B, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24611007>

[5] M. Kwan, R. Safavi, and Y. Wang. *Counting perfect matchings in Dirac hypergraphs*. Combinatorica **46** (2026), article 5. <https://doi.org/10.1007/s00493-025-00194-8>

[6] J. P. Traverso Gianini. *Triangle decompositions I: Formalizing the Nash–Williams theorem in Lean*. Preprint 1.0 (2026), Appendix A. <https://doi.org/10.5281/zenodo.23428173>

[7] J. P. Traverso Gianini. *Lean sources for Triangle decompositions I*. Revision [2603197](https://github.com/jtraverso/nash-williams-lean/tree/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18), in particular [Configs](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/Configs.lean#L221), [HingeCount](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/HingeCount.lean), and [SignedCertificateHosts](https://github.com/jtraverso/nash-williams-lean/blob/2603197abdbf0a600ec663f6f046f70fbd209d4a/RequestProject/NW18/Case124/SignedCertificateHosts.lean).

[8] J. P. Traverso Gianini. *Triangle decompositions II: Robust absorption for typed triangles*. Preprint 1.0 (2026), Lemma SC. <https://doi.org/10.5281/zenodo.23502224>

[9] M. Delcourt and L. Postle. *Refined absorption: A new proof of the existence conjecture*. arXiv:2402.17855v1 (2024). <https://arxiv.org/abs/2402.17855v1>

[10] N. Linial and Z. Luria. *An upper bound on the number of Steiner triple systems*. Random Structures & Algorithms **43** (2013), 399–406. <https://doi.org/10.1002/rsa.20487>

[11] D. A. Freedman. *On tail probabilities for martingales*. Annals of Probability **3** (1975), 100–118. <https://doi.org/10.1214/aop/1176996452>

[12] N. Alon and J. H. Spencer. *The probabilistic method*. 4th ed., Wiley, 2016, Lemma 5.1.1.

[13] J. P. Traverso Gianini. *The exact Steiner triple system codegree threshold and stability of the Lee obstruction*. Paper C, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.24788612>

[14] J. P. Traverso Gianini. *Sharp demand bounds for fractional triangle decompositions in dense simplicial complexes*. Paper D, preprint 1.0 (2026). <https://doi.org/10.5281/zenodo.25852581> · [Upper bound in the Lean companion](https://github.com/jtraverso/dense-triangle-decompositions/blob/paper-d-v1.0/preprints/DEMAND/05_formalization/lean/MixedGibbs.lean#L768).

[15] Q. Liu. *A sharp local criterion for fractional triangle decompositions*. Version 1.3.0 (2026). <https://doi.org/10.5281/zenodo.25820617>
