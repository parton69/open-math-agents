import OddHighExponent.Certificate043

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk352 : Certificate := (E (P (P (P (P (P (S (State.search 7 8 19 5) chunk231) (S (State.power 7 8 17 1 4) chunk245)) D) (S (State.power 7 8 13 1 4) chunk276)) (E (J 13 (P (P (S (State.search 77 96 19 4) chunk301) (E (J 99 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (P (P (P (P (P (P (P D D) (E (J 4163 D) D)) D) D) D) D) D) D)) (E (J 201 (P (P (P (P (P (P D D) (E (J 5277 D) D)) D) D) D) D)) D)) D) (E (J 207 (P (P (P (P D D) D) (E (J 11795 D) D)) D)) D)) (E (J 209 (P (P (P D D) D) (E (J 32461 D) D))) D)) D) D) D) D) (E (J 223 D) D)) (E (J 225 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 247 D) D)) D) (E (J 257 D) D)) D) D) (E (J 273 D) D)) D) D) (E (J 295 D) D)) (E (J 303 D) D)) D) D) D) D) (E (J 355 D) D)) (E (J 367 D) D)) D) D) (E (J 419 D) D)) D) (E (J 467 D) D)) D) D) D) D) D) D) (E (J 853 D) D)) D) (E (J 1177 D) D)) (E (J 1473 D) D)) D) (E (J 3133 D) D)) (E (J 7775 D) D))) (E (J 147 D) (E (J 151 D) (E (J 151 D) D))))) D)) (S (State.power 7 8 11 2 4) chunk310))) D) (E (P (S (State.search 49 57 11 5) chunk344) D) (E (P (S (State.search 343 400 11 5) chunk351) D) (E (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P D (E (P (P D D) (E (J 37 D) D)) D)) D) D) D)) D) (E (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 59 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 75 D) D)) D) D) (E (J 123 D) D)) (E (J 169 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 91 D) D)) D)) D) D) (E (J 29 (P (P (P (P D (E (J 137 D) D)) D) D) (E (J 469 D) D))) D)) D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P (P (P (P (P (P (P D D) (E (J 35 (P D (E (J 937 D) D))) D)) (E (J 37 D) D)) D) D) (E (J 57 D) D)) D) (E (J 121 D) D)) (E (J 429 D) D))) (E (J 17 (P D (E (J 367 D) D))) D))) (E (J 19 (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) (E (J 77 D) D)) D) D) (E (J 247 D) D)) D)) (E (J 25 D) D))) D) (E (P (P (P (P (P D (E (P (P D D) (E (J 39 D) D)) D)) D) (E (J 15 (P (P (P D D) (E (J 121 D) D)) (E (J 439 D) D))) D)) (E (J 19 (P (P D (E (J 251 D) D)) D)) (E (J 25 D) D))) D) (E (P (P D (E (J 19 D) D)) D) D))))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk352 : (State.power 1 1 7 1 5).Closed :=
  checkCertificate_sound cert_chunk352 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk353 : Certificate := (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (P (P (P D D) (E (P (P (P D (E D D)) D) D) (E (P D D) D))) D) (E (P (P D (E (P (P D D) D) D)) D) D))) (E (P (P D D) (E (P (P (P D D) (E (P (P D D) D) D)) D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 63 D) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P D D) (E (P (P (P D (E (J 65 D) D)) D) D) D)) D) D))) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E D D)) D) D) (E (J 67 D) D)) D) D) (E (P (P D D) D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) (E (J 77 D) D)) D) D) (E (J 95 D) (E (J 99 D) D))) D) (E (P (P (P (P (P (P D D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) D))) (E (P (P (P (P (P D D) D) (E (P (P (P D (E (J 69 D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (J 81 D) D)) D) D) (E (J 99 D) D)) D) D)) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 65 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 71 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P D D) D) (E (J 81 D) D)) D) D) (E (J 101 D) D)) D) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk353 : (State.search 5 6 37 5).Closed :=
  checkCertificate_sound cert_chunk353 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk354 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) D)) (E (J 65 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 77 D) D)) D) D) (E (J 91 D) D)) D) D) (E (P (P (P D (E (J 95 D) D)) D) D) D))) D) (E (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 97 D) D)) D) D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 69 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (P (P (P (P D D) (E (J 107 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) (E (J 127 D) (E (J 133 D) D))) D) D) (E (J 183 D) (E (J 199 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 201 D) D)) D) D))) (E (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk354 : (State.search 155 192 41 4).Closed :=
  checkCertificate_sound cert_chunk354 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk355 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 71 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (P (P (P (P (P D D) D) (E (J 147 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) D)) (E (J 99 D) D)) D) (E (J 109 D) D)) D) D) (E (J 129 D) D)) (E (J 139 D) D)) D) D) (E (J 189 D) (E (J 203 D) D))) D) D) (E (J 345 D) (E (J 407 D) D))) D) (E (P (P (P (P (P (P (P (P (P D (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 421 D) D)) D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) (E (J 125 D) D)) D) D) (E (J 151 D) D)) (E (J 165 D) D)) D) D) (E (J 241 D) (E (J 263 D) D))) D) D) (E (J 557 D) (E (J 741 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P D D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 825 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk355 : (State.search 5735 7296 41 3).Closed :=
  checkCertificate_sound cert_chunk355 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk356 : Certificate := (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P D D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) (E (J 223 D) D)) D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P D D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 527 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 141 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 317 D) D)) D) D) (E (J 1273 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk356 : (State.search 4805 5958 37 4).Closed :=
  checkCertificate_sound cert_chunk356 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk357 : Certificate := (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) D)) D) D) (E (P D D) D))) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P D D) (E (J 121 D) D)) D) D) D))) D) (E (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P D D) D) (E (J 121 D) D)) D) D) D)) D) D))) (E (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 69 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 71 D) D)) D) D) (E (J 81 D) D)) (E (J 83 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 81 D) D)) D) (E (J 87 D) D)) D) D) (E (J 99 D) D)) (E (J 105 D) D)) D) D) (E (J 131 D) (E (J 137 D) D))) D) D) (E (P (P (P (P D D) (E (J 139 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 105 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) (E (J 187 D) D))) D) D) (E (J 301 D) (E (J 347 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 141 D) D)) D) D) (E (J 193 D) D)) D) D) (E (J 357 D) D)) D) D))) (E (P (P (P (P (P (P D (E (P (P D D) D) D)) D) D) (E (P (P (P (P (P (P D (E (J 111 D) D)) D) D) (E (J 141 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P D (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 195 D) D)) D) D) (E (J 365 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk357 : (State.search 145 180 41 4).Closed :=
  checkCertificate_sound cert_chunk357 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk358 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 73 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 79 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 101 D) D)) (E (J 107 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) (E (J 143 D) D)) D) D) (E (J 197 D) (E (J 213 D) D))) D) D) (E (P (P (P (P (P D D) D) (E (J 217 D) D)) D) D) D))) D) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 107 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 179 D) D)) (E (J 199 D) D)) D) D) (E (J 321 D) (E (J 361 D) D))) D) D) (E (J 1337 D) (E (J 3283 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P D (E (J 199 D) D)) (E (J 223 D) D)) D) D) (E (J 387 D) D)) D) D) (E (J 4557 D) D))) D))) (E (J 47 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 257 D) D)) D) D) (E (J 499 D) (E (J 605 D) D))) D) D)) (E (J 49 (P (P (P (P (P (P (P D D) (E (J 259 D) D)) (E (J 303 D) D)) D) D) (E (J 703 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk358 : (State.search 5365 6840 41 3).Closed :=
  checkCertificate_sound cert_chunk358 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk359 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 83 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 151 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) (E (J 135 D) D)) (E (J 141 D) D)) D) (E (J 161 D) D)) D) D) (E (J 209 D) D)) (E (J 237 D) D)) D) D) (E (P (P D D) D) D))) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) (E (J 113 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 133 D) D)) D) D) (E (J 149 D) D)) D) (E (J 165 D) D)) D) D) (E (J 197 D) D)) (E (J 213 D) D)) D) (E (J 259 D) D)) D) D) (E (J 417 D) D)) (E (J 541 D) D)) D) D)) (E (J 53 (P (P (P (P D (E (J 511 D) D)) (E (J 711 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk359 : (State.search 4495 5760 47 3).Closed :=
  checkCertificate_sound cert_chunk359 _ (by decide +kernel)

end OddHighExponent
