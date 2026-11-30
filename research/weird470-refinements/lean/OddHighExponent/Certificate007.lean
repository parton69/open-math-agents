import OddHighExponent.Certificate006

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk56 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 85 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 91 D) D)) (E (J 93 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 109 D) D)) D) (E (J 119 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 93 D) D)) D) (E (J 99 D) D)) D) D) (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 129 D) D)) D) D) (E (J 157 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 123 D) D)) D) D) (E (J 141 D) D)) (E (J 149 D) D)) D) (E (J 169 D) D)) D) D) (E (J 225 D) D)) (E (J 257 D) D)) D) D) D)) D) D) (E (J 53 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 123 D) D)) D) D) D) (E (J 139 D) D)) D) D) (E (J 157 D) D)) D) (E (J 173 D) D)) D) D) (E (J 211 D) D)) (E (J 229 D) D)) D) (E (J 283 D) D)) D) D) (E (J 481 D) D)) (E (J 653 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk56 : (State.search 41503 53200 47 3).Closed :=
  checkCertificate_sound cert_chunk56 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk57 : Certificate := (E (J 23 (P (P (P (P (P (P (P (P (P (P (P (S (State.search 41503 53200 47 3) chunk56) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 147 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 225 D) D)) D) (E (J 261 D) D)) D) D) (E (J 357 D) D)) (E (J 413 D) D)) D) (E (J 631 D) D)) D) D) (E (J 7175 D) D))) D)) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) D) (E (J 161 D) D)) (E (J 167 D) D)) D) (E (J 177 D) D)) (E (J 183 D) D)) D) (E (J 199 D) D)) D) D) D) (E (J 243 D) D)) D) D) (E (J 301 D) D)) D) (E (J 369 D) D)) D) D) (E (J 593 D) D)) (E (J 765 D) D)) D) (E (J 2097 D) D)) D)) D)) D) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 255 D) D)) D) (E (J 279 D) D)) (E (J 293 D) D)) D) (E (J 327 D) D)) (E (J 349 D) D)) D) (E (J 405 D) D)) D) D) D) (E (J 645 D) D)) D) D) (E (J 1341 D) D)) D) (E (J 7023 D) D))) D)) D) D) (E (J 129 D) (E (J 149 D) D))) (E (J 181 D) (E (J 229 D) D))) D) D)) (E (J 25 (P (P (P (P (P (P (P (P (P (P D D) (E (J 63 D) D)) (E (J 67 D) D)) D) (E (J 81 D) D)) D) D) (E (J 143 D) D)) (E (J 207 D) D)) D)) (E (J 25 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk57 : (State.power 343 400 11 2 3).Closed :=
  checkCertificate_sound cert_chunk57 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk58 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D (E (P D D) (E (P D D) D))) (E (P (P D D) (E (J 39 D) (E (J 41 D) D))) (E (P (P (P D D) D) (E (J 41 D) D)) D))) D) D) (E (P (P (P (P D (E (P D D) D)) (E (P (P (P D D) D) (E (J 41 D) D)) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (J 41 D) D)) D) D) (E (P (P (P D (E (J 43 D) D)) D) D) D))) (E (P (P (P (P (P D D) (E (J 45 D) D)) D) D) (E (J 59 D) (E (J 63 D) D))) (E (P (P (P (P (P D D) (E (J 49 D) D)) D) D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 53 D) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 77 D) (E (J 81 D) D))) D) D) (E (J 125 D) (E (J 143 D) D))) (E (J 171 D) (E (J 213 D) D))) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) (E (J 89 D) D)) D) D) (E (J 161 D) D)) (E (J 247 D) D)) D)) D))) D) (E (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D (E D D)) D) (E (J 47 D) D)) D) D) D)) (E (P (P (P (P (P (P (P D (E D D)) (E (J 45 D) D)) D) (E (J 51 D) D)) D) D) (E (J 71 D) D)) D)) D) D) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 61 D) D)) D) (E (J 71 D) D)) (E (J 77 D) D)) D) (E (J 95 D) D)) D) D) (E (J 187 D) D)) (E (J 311 D) D)) D)) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk58 : (State.search 2401 2801 19 4).Closed :=
  checkCertificate_sound cert_chunk58 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk59 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (P (P (P (P (P (P D (E (J 45 D) D)) (E (J 49 D) D)) D) (E (J 55 D) D)) D) D) (E (P (P (P (P D D) (E (J 59 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P D D) (E (J 51 D) D)) (E (J 53 D) D)) D) (E (J 63 D) (E (J 65 D) D))) D) D) (E (J 93 D) (E (J 101 D) D))) (E (P (P (P (P (P D D) (E (J 67 D) D)) D) D) (E (J 103 D) D)) D))) D) D) (E (J 29 (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 65 D) D)) D) D) (E (J 77 D) D)) D) (E (J 91 D) D)) (E (J 101 D) D)) D) (E (J 139 D) (E (J 153 D) D))) D) D) (E (J 471 D) (E (J 895 D) D)))) (E (J 29 (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) (E (J 109 D) D)) (E (J 125 D) D)) D) (E (J 185 D) D)) D) D) (E (J 3183 D) D))) D))) D) (E (J 39 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 87 D) D)) (E (J 89 D) D)) D) (E (J 97 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) D) (E (J 155 D) D)) D) D) (E (J 245 D) D)) D) (E (J 465 D) D)) (E (J 959 D) (E (J 2169 D) D)))) (E (J 43 (P (P (P (P (P D (E (J 261 D) D)) D) D) (E (J 685 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk59 : (State.search 40817 50418 19 3).Closed :=
  checkCertificate_sound cert_chunk59 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk60 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) D) (E (P (P (P (P (P D (E (J 55 D) D)) D) D) (E (J 65 D) D)) D) D)) (E (P (P (P (P (P (P (P D D) (E (J 59 D) D)) D) D) (E (J 69 D) D)) D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 61 D) D)) D) D) (E (J 71 D) D)) D) D) (E (J 85 D) D)) D) (E (J 101 D) D)) (E (J 115 D) D)) D) D)) D) D) (E (J 35 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 77 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D) (E (J 111 D) D)) D) D) (E (J 149 D) D)) D) (E (J 211 D) D)) (E (J 275 D) D)) D) (E (J 937 D) (E (J 2817 D) D)))) (E (J 35 (P (P (P D (E (J 379 D) D)) D) (E (J 17117 D) D))) D))) (E (J 37 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 113 D) D)) D) D) (E (J 145 D) D)) D) D) (E (J 221 D) D)) D) (E (J 385 D) D)) (E (J 673 D) D)) D)) (E (J 39 (P (P D (E (J 693 D) D)) (E (J 2985 D) D))) D))) D) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 123 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 173 D) D)) D) D) (E (J 201 D) D)) D) (E (J 229 D) D)) D) D) (E (J 301 D) D)) (E (J 339 D) D)) D) (E (J 473 D) D)) D) D) (E (J 1509 D) D)) (E (J 8607 D) D))) (E (J 65 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk60 : (State.search 31213 39214 23 3).Closed :=
  checkCertificate_sound cert_chunk60 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk61 : Certificate := (P (P (P (S (State.search 2401 2801 19 4) chunk58) (E (S (State.search 40817 50418 19 3) chunk59) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D (E (J 45 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P D (E (J 49 D) D)) D) (E (J 53 D) D)) (E (J 57 D) D)) D) (E (J 67 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) (E (J 133 D) D)) D)) D) D) (E (J 31 (P (P (P (P (P (P (P (P (P (P (P D (E (J 83 D) D)) D) D) (E (J 105 D) D)) D) (E (J 131 D) D)) (E (J 153 D) D)) D) (E (J 253 D) D)) D) D)) D)) D) (E (J 45 (P (P (P (P (P D D) (E (J 313 D) D)) D) D) (E (J 1215 D) D))) D)) (E (P D (E (J 45 D) D)) D)))) D) (E (J 15 (P (P (P (S (State.search 31213 39214 23 3) chunk60) D) (E (J 121 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 543 D) D)) D) D) (E (J 629 D) D)) (E (J 665 D) D)) D) D) D) D) (E (J 979 D) D)) (E (J 1091 D) D)) D) D) (E (J 1709 D) D)) D) (E (J 2885 D) D)) D) D)) (E (J 179 D) (E (J 183 D) D)))) (E (J 429 D) D))) (E (J 17 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) (E (P (P (P (P D D) D) (E (J 99 D) D)) D) D)) (E (P (P (P (P (P D D) D) (E (J 113 D) D)) D) (E (J 145 D) D)) D)) D) (E (P (P (P (P (P (P (P (P D (E (J 115 D) D)) D) D) (E (J 159 D) D)) D) (E (J 229 D) D)) (E (J 309 D) D)) D) D)) D) D) (E (J 43 (P (P (P (P (P (P (P D D) D) (E (J 281 D) D)) D) D) (E (J 831 D) D)) D)) D)) (E (J 49 (P (P (P (P D D) D) (E (J 709 D) D)) D)) D)) D) D) (E (J 85 D) D)) D) (E (J 367 D) (E (J 12187 D) D)))) (E (J 17 (P (P (P D (E (J 89 D) D)) D) (E (J 435 D) D))) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk61 : (State.search 2401 2801 13 4).Closed :=
  checkCertificate_sound cert_chunk61 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk62 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) D) D)) (E (P (P (P D D) D) (E (J 73 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 145 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) (E (J 147 D) D)) D) D) (E (J 203 D) D)) D) D) (E (J 393 D) D)) D) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 117 D) D)) D) (E (J 129 D) D)) D) D) (E (J 161 D) D)) (E (J 175 D) D)) D) D) (E (J 263 D) D)) D) D) (E (J 699 D) D)) D)) D)) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 103 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 125 D) D)) D) (E (J 135 D) D)) D) D) (E (J 159 D) D)) (E (J 169 D) D)) D) (E (J 195 D) D)) D) D) (E (J 273 D) D)) (E (J 321 D) D)) D) D) (E (J 819 D) D)) D)) (E (J 51 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk62 : (State.search 26411 33612 37 3).Closed :=
  checkCertificate_sound cert_chunk62 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk63 : Certificate := (E (J 19 (P (P (P (P (P (P (P (P (S (State.search 26411 33612 37 3) chunk62) D) D) (E (J 65 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 137 D) D)) D) (E (J 143 D) D)) D) D) D) D) D) D) (E (J 165 D) D)) D) (E (J 175 D) D)) (E (J 181 D) D)) D) (E (J 193 D) D)) (E (J 201 D) D)) D) (E (J 219 D) D)) D) D) D) (E (J 273 D) D)) D) D) (E (J 349 D) D)) D) (E (J 443 D) D)) D) D) (E (J 815 D) D)) (E (J 1183 D) D)) D) (E (J 63553 D) D))) (E (J 71 D) D))) (E (J 77 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 181 D) D)) (E (J 185 D) D)) D) D) (E (J 197 D) D)) D) (E (J 207 D) D)) D) D) D) D) D) D) (E (J 259 D) D)) D) (E (J 281 D) D)) (E (J 295 D) D)) D) (E (J 331 D) D)) (E (J 353 D) D)) D) (E (J 413 D) D)) D) D) D) (E (J 665 D) D)) D) D) (E (J 1425 D) D)) D) (E (J 10081 D) D))) (E (J 85 D) D))) D) D) (E (J 247 D) (E (J 451 D) D))) D)) (E (J 25 (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 55 D) D)) D) (E (J 61 D) D)) (E (J 65 D) D)) D) (E (J 79 D) D)) D) D) (E (J 135 D) D)) (E (J 193 D) D)) D)) (E (J 25 (P D D)) (E (J 25 D) D))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk63 : (State.power 2401 2801 11 1 3).Closed :=
  checkCertificate_sound cert_chunk63 _ (by decide +kernel)

end OddHighExponent
