import numpy as np,networkx as nx,itertools as it
g=nx.icosahedral_graph()
D=np.array([[nx.shortest_path_length(g,i,j) for j in range(12)]for i in range(12)])
