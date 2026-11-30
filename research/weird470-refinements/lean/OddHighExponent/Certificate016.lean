import OddHighExponent.Certificate015

namespace OddHighExponent
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk128 : Certificate := (P (P (P (P (P (P (P (P (P (P (S (State.search 605 798 157 3) chunk127) D) D) (E (J 237 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1259 D) D)) D) D) D) D) (E (J 1483 D) D)) (E (J 1541 D) D)) D) (E (J 1673 D) D)) D) D) (E (J 1929 D) D)) (E (J 2037 D) D)) D) D) (E (J 2461 D) D)) D) D) (E (J 3147 D) D)) D) D) (E (J 4441 D) D)) D) D) D) D) (E (J 16539 D) D)) (E (J 38639 D) D))) D)) (E (J 241 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 1417 D) D)) D) D) D) D) (E (J 1707 D) D)) (E (J 1783 D) D)) D) (E (J 1963 D) D)) D) D) (E (J 2327 D) D)) (E (J 2485 D) D)) D) D) (E (J 3145 D) D)) D) D) (E (J 4357 D) D)) D) D) (E (J 7309 D) D)) D) D) D) D)) D)) D) D) D) D) (E (J 273 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 2363 D) D)) D) (E (J 2621 D) D)) D) D) D) D) D) D) (E (J 4419 D) D)) D) D) D) D) (E (J 9425 D) D)) (E (J 12339 D) D)) D) (E (J 33513 D) D)) D)) D)) (E (J 281 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 2947 D) D)) (E (J 3135 D) D)) D) (E (J 3607 D) D)) D) D) D) D) D) D) (E (J 8195 D) D)) D) D) D) D) (E (J 544731 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk128 : (State.search 605 798 137 3).Closed :=
  checkCertificate_sound cert_chunk128 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk129 : Certificate := (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) (E (J 63 D) D))) D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D))) D) D) (E (P (P (P (P (P D D) D) (E (P (P (P (P D (E D D)) (E (J 63 D) D)) D) D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (J 67 D) (E (J 69 D) D))) (E (J 71 D) (E (J 71 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 105 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk129 : (State.search 25 31 43 4).Closed :=
  checkCertificate_sound cert_chunk129 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk130 : Certificate := (P (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) (E (J 65 D) D))) (E (P (P D D) (E (J 65 D) D)) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) (E (J 75 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) (E (J 79 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) (E (J 75 D) D))) D) (E (J 79 D) (E (J 81 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (J 93 D) (E (J 97 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 81 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) D) (E (J 121 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 87 D) D))) D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 107 D) (E (J 111 D) D))) (E (J 115 D) (E (J 119 D) D))) D) D) (E (J 147 D) (E (J 155 D) D))) D) D) (E (J 225 D) (E (J 251 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 159 D) D)) D) D) (E (J 255 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk130 : (State.search 1025 1302 43 3).Closed :=
  checkCertificate_sound cert_chunk130 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk131 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E (J 69 D) D)) D) D) D))) (E (P (P (P (P D (E (J 69 D) (E (J 71 D) D))) D) D) (E (J 77 D) (E (J 79 D) D))) (E (P (P (P (P D (E (J 71 D) D)) D) D) (E (J 79 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D (E (J 75 D) D))) (E (J 75 D) (E (J 77 D) D))) D) (E (J 81 D) (E (J 81 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 99 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 93 D) D)) (E (J 99 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) (E (J 83 D) D))) D) D) (E (J 89 D) (E (J 89 D) D))) (E (J 91 D) (E (J 93 D) D))) D) (E (J 99 D) (E (J 101 D) D))) D) D) (E (J 115 D) (E (J 119 D) D))) (E (J 123 D) (E (J 129 D) D))) D) D) (E (J 161 D) (E (J 171 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 95 D) D)) D) (E (J 103 D) D)) D) D) (E (J 123 D) D)) (E (J 131 D) D)) D) D) (E (J 175 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) (E (J 93 D) D))) D) (E (J 97 D) (E (J 97 D) D))) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 111 D) (E (J 115 D) D))) D) (E (J 123 D) (E (J 127 D) D))) D) D) (E (J 149 D) (E (J 157 D) D))) (E (J 163 D) (E (J 171 D) D))) D) D) (E (J 237 D) (E (J 257 D) D))) D) D) (E (J 537 D) (E (J 705 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) D)) D) (E (J 101 D) D)) D) D) (E (J 113 D) D)) (E (J 119 D) D)) D) (E (J 131 D) D)) D) D) (E (J 163 D) D)) (E (J 179 D) D)) D) D) (E (J 271 D) D)) D) D) (E (J 751 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk131 : (State.search 925 1178 43 3).Closed :=
  checkCertificate_sound cert_chunk131 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk132 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E (J 71 D) D)) D) D) D)) (E (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) D)) D) (E (J 85 D) D)) D) D) (E (J 97 D) D)) (E (J 103 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) D)) D) D) (E (J 95 D) D)) (E (J 97 (P D D)) D)) D) (E (J 107 D) D)) D) D) (E (J 127 D) D)) (E (J 135 D) D)) D) D) (E (J 183 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 135 D) D)) D) D) (E (J 167 D) D)) (E (J 185 D) D)) D) D) (E (J 285 D) D)) D) D) (E (J 871 D) D)) D) D)) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 141 D) D)) D) (E (J 159 D) D)) D) D) (E (J 207 D) D)) (E (J 233 D) D)) D) D) (E (J 415 D) D)) D) D) (E (J 24689 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk132 : (State.search 34225 43617 41 3).Closed :=
  checkCertificate_sound cert_chunk132 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk133 : Certificate := (P (P (P (S (State.search 25 31 43 4) chunk129) (E (S (State.search 1025 1302 43 3) chunk130) (E (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (P (P D D) (E (J 67 D) D)) D)) D) D) (E (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) (E (J 77 D) D)) D) (E (J 83 D) D)) D) D) (E (J 95 D) D)) (E (J 99 D) D)) D) D) (E (J 123 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) (E (J 259 D) D)) D) D)) D))) D) (E (P (P (S (State.search 925 1178 43 3) chunk131) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) (E (J 95 D) D))) D) D) (E (J 101 D) (E (J 103 D) D))) D) (E (J 107 D) (E (J 109 D) D))) D) D) (E (J 121 D) (E (J 125 D) D))) (E (J 127 D) (E (J 131 D) D))) D) (E (J 143 D) (E (J 147 D) D))) D) D) (E (J 179 D) (E (J 189 D) D))) (E (J 199 D) (E (J 211 D) D))) D) D) (E (J 321 D) (E (J 361 D) D))) D) D) (E (J 1331 D) (E (J 3243 D) D)))) (E (J 45 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) (E (J 107 D) D)) D) (E (J 115 D) D)) D) D) (E (J 131 D) D)) (E (J 137 D) D)) D) (E (J 155 D) D)) D) D) (E (J 201 D) D)) (E (J 225 D) D)) D) D) (E (J 395 D) D)) D) D) (E (J 5849 D) D))) D))) D) (E (P (S (State.search 34225 43617 41 3) chunk132) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk133 : (State.search 25 31 37 4).Closed :=
  checkCertificate_sound cert_chunk133 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk134 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P D (E (J 75 D) (E (J 77 D) D))) (E (P D (E (J 77 D) D)) D))) D) (E (P (P (P (P D D) (E (J 81 D) (E (J 81 D) D))) (E (J 83 D) (E (J 85 D) D))) D) (E (P (P (P (P (P D D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 83 D) (E (J 85 D) D))) D) D) (E (J 91 D) (E (J 93 D) D))) (E (J 95 D) (E (J 95 D) D))) D) (E (J 103 D) (E (J 105 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 87 D) (E (J 89 D) D))) D) D) (E (J 95 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (J 129 D) (E (J 133 D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 111 D) D)) D) D) (E (J 133 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) (E (J 99 D) D))) D) (E (J 105 D) (E (J 105 D) D))) D) D) (E (J 117 D) (E (J 119 D) D))) (E (J 123 D) (E (J 125 D) D))) D) (E (J 137 D) (E (J 141 D) D))) D) D) (E (J 169 D) (E (J 177 D) D))) (E (J 187 D) (E (J 197 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk134 : (State.search 775 992 53 3).Closed :=
  checkCertificate_sound cert_chunk134 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk135 : Certificate := (P (P (P (P (P (S (State.search 775 992 53 3) chunk134) D) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 105 D) D)) D) D) D) (E (J 115 D) (E (J 117 D) D))) D) D) (E (J 127 D) (E (J 131 D) D))) D) (E (J 139 D) (E (J 141 D) D))) D) D) (E (J 161 D) (E (J 167 D) D))) (E (J 173 D) (E (J 179 D) D))) D) (E (J 201 D) (E (J 211 D) D))) D) D) (E (J 285 D) (E (J 307 D) D))) (E (J 337 D) (E (J 373 D) D))) D) D) (E (J 929 D) (E (J 1375 D) D))) D)) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 135 D) D)) D) (E (J 147 D) D)) D) D) (E (J 175 D) D)) (E (J 187 D) D)) D) (E (J 221 D) D)) D) D) (E (J 325 D) D)) (E (J 397 D) D)) D) D) (E (J 1579 D) D))) D))) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) D)) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) D) D) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 171 D) (E (J 175 D) D))) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 237 D) (E (J 247 D) D))) (E (J 259 D) (E (J 273 D) D))) D) (E (J 331 D) (E (J 357 D) D))) D) D) (E (J 635 D) (E (J 765 D) D))) (E (J 975 D) (E (J 1345 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 187 D) D)) D) (E (J 211 D) D)) D) D) (E (J 269 D) D)) (E (J 301 D) D)) D) (E (J 401 D) D)) D) D) (E (J 957 D) D)) (E (J 2011 D) D))) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk135 : (State.search 775 992 43 3).Closed :=
  checkCertificate_sound cert_chunk135 _ (by decide +kernel)

end OddHighExponent
