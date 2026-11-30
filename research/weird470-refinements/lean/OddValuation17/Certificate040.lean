import OddValuation17.Certificate039

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk320 : Certificate := (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 115 D) (E (J 115 D) D))) (E (J 117 D) (E (J 117 D) D))) D) (E (J 121 D) (E (J 123 D) D))) (E (J 125 D) (E (J 127 D) D))) D) (E (J 131 D) (E (J 133 D) D))) D) D) D) (E (J 149 D) (E (J 153 D) D))) D) D) (E (J 171 D) (E (J 175 D) D))) D) (E (J 189 D) (E (J 195 D) D))) D) D) (E (J 237 D) (E (J 247 D) D))) (E (J 259 D) (E (J 273 D) D))) D) (E (J 331 D) (E (J 357 D) D))) D) D) (E (J 635 D) (E (J 765 D) D))) (E (J 975 D) (E (J 1345 D) D))) D)) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 117 D) D)) D) (E (J 121 D) D)) (E (J 125 D) D)) D) (E (J 131 D) D)) (E (J 133 D) D)) D) (E (J 141 D) D)) D) D) D) (E (J 163 D) D)) D) D) (E (J 187 D) D)) D) (E (J 211 D) D)) D) D) (E (J 269 D) D)) (E (J 301 D) D)) D) (E (J 401 D) D)) D) D) (E (J 957 D) D)) (E (J 2011 D) D))) (E (J 57 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk320 : (State.power 775 992 43 1 2).Closed :=
  checkCertificate_sound cert_chunk320 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk321 : Certificate := (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 125 D) (E (J 127 D) D))) D) (E (J 131 D) (E (J 133 D) D))) (E (J 135 D) (E (J 135 D) D))) D) (E (J 141 D) (E (J 143 D) D))) (E (J 145 D) (E (J 147 D) D))) D) (E (J 155 D) (E (J 157 D) D))) D) D) D) (E (J 179 D) (E (J 183 D) D))) D) D) (E (J 211 D) (E (J 217 D) D))) D) (E (J 241 D) (E (J 251 D) D))) D) D) (E (J 321 D) (E (J 341 D) D))) (E (J 365 D) (E (J 393 D) D))) D) (E (J 523 D) (E (J 591 D) D))) D) D) (E (J 2155 D) (E (J 5011 D) D)))) (E (J 61 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) (E (J 135 D) D)) D) (E (J 143 D) D)) (E (J 145 D) D)) D) (E (J 153 D) D)) (E (J 159 D) D)) D) (E (J 169 D) D)) D) D) D) (E (J 201 D) D)) D) D) (E (J 239 D) D)) D) (E (J 279 D) D)) D) D) (E (J 393 D) D)) (E (J 463 D) D)) D) (E (J 753 D) D)) D) D)) (E (J 61 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk321 : (State.power 775 992 41 1 2).Closed :=
  checkCertificate_sound cert_chunk321 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk322 : Certificate := (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 143 D) D)) (E (J 145 D) D)) D) D) (E (J 153 D) D)) D) (E (J 157 D) (E (J 159 D) D))) D) D) D) D) D) D) (E (J 187 D) (E (J 189 D) D))) D) (E (J 199 D) (E (J 203 D) D))) (E (J 205 D) (E (J 209 D) D))) D) (E (J 223 D) (E (J 227 D) D))) (E (J 231 D) (E (J 237 D) D))) D) (E (J 257 D) (E (J 263 D) D))) D) D) D) (E (J 335 D) (E (J 349 D) D))) D) D) (E (J 459 D) (E (J 491 D) D))) D) (E (J 635 D) (E (J 705 D) D))) D) D) (E (J 1823 D) (E (J 2755 D) D))) (E (J 5969 D) D))) (E (J 73 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) (E (J 159 D) D)) (E (J 161 D) D)) D) D) (E (J 171 D) D)) D) (E (J 179 D) D)) D) D) D) D) D) D) (E (J 215 D) D)) D) (E (J 231 D) D)) (E (J 241 D) D)) D) (E (J 263 D) D)) (E (J 279 D) D)) D) (E (J 313 D) D)) D) D) D) (E (J 441 D) D)) D) D) (E (J 681 D) D)) D) (E (J 1157 D) D)) D) D)) (E (J 73 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk322 : (State.power 775 992 37 1 2).Closed :=
  checkCertificate_sound cert_chunk322 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk323 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) (E (P (P D D) (E (J 81 D) D)) D)) D) (E (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 87 D) D)) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 105 D) D)) (E (J 111 D) D)) D) (E (J 121 D) D)) D) D) (E (J 147 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 101 D) D)) D) D) (E (J 109 D) D)) D) (E (J 117 D) D)) D) D) (E (J 133 D) D)) (E (J 139 D) D)) D) (E (J 159 D) D)) D) D) (E (J 205 D) D)) (E (J 231 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk323 : (State.search 24025 30783 53 3).Closed :=
  checkCertificate_sound cert_chunk323 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk324 : Certificate := (P (P (P (P (P (S (State.search 24025 30783 53 3) chunk323) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 109 D) D)) (E (J 111 D) D)) D) (E (J 117 D) D)) D) D) D) (E (J 131 D) D)) D) D) (E (J 147 D) D)) D) (E (J 161 D) D)) D) D) (E (J 193 D) D)) (E (J 209 D) D)) D) (E (J 253 D) D)) D) D) (E (J 399 D) D)) (E (J 511 D) D)) D) D) (E (J 14513 D) D))) (E (J 53 D) D))) D) (E (J 57 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 125 D) D)) D) (E (J 129 D) D)) (E (J 133 D) D)) D) (E (J 139 D) D)) (E (J 143 D) D)) D) (E (J 151 D) D)) D) D) D) (E (J 177 D) D)) D) D) (E (J 205 D) D)) D) (E (J 235 D) D)) D) D) (E (J 311 D) D)) (E (J 351 D) D)) D) (E (J 497 D) D)) D) D) (E (J 1771 D) D)) (E (J 56151 D) D))) (E (J 59 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk324 : (State.search 24025 30783 43 3).Closed :=
  checkCertificate_sound cert_chunk324 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk325 : Certificate := (P (P (P (S (State.search 24025 30783 43 3) chunk324) (E (J 63 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) D) D) D) (E (J 145 D) D)) D) (E (J 151 D) D)) (E (J 155 D) D)) D) (E (J 165 D) D)) (E (J 171 D) D)) D) (E (J 183 D) D)) D) D) D) (E (J 219 D) D)) D) D) (E (J 267 D) D)) D) (E (J 319 D) D)) D) D) (E (J 473 D) D)) (E (J 577 D) D)) D) (E (J 1109 D) D)) D)) (E (J 65 D) D))) D) (E (J 75 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 153 D) D)) (E (J 155 D) D)) D) D) D) D) (E (J 167 D) D)) (E (J 169 D) D)) D) D) (E (J 179 D) D)) D) (E (J 189 D) D)) D) D) D) D) D) D) (E (J 231 D) D)) D) (E (J 249 D) D)) (E (J 259 D) D)) D) (E (J 287 D) D)) (E (J 303 D) D)) D) (E (J 345 D) D)) D) D) D) (E (J 507 D) D)) D) D) (E (J 855 D) D)) D) (E (J 1761 D) D)) D)) (E (J 79 D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk325 : (State.search 24025 30783 37 3).Closed :=
  checkCertificate_sound cert_chunk325 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk326 : Certificate := (E (P (P (P (P (P (P (P (P (P (P (P (P (P (S (State.search 775 992 59 3) chunk318) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) (E (J 91 D) D))) D) D) (E (J 97 D) (E (J 99 D) D))) D) (E (J 105 D) (E (J 105 D) D))) D) D) (E (J 117 D) (E (J 119 D) D))) (E (J 123 D) (E (J 125 D) D))) D) (E (J 137 D) (E (J 141 D) D))) D) D) (E (J 169 D) (E (J 177 D) D))) (E (J 187 D) (E (J 197 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) D))) D) D) (S (State.power 775 992 47 1 2) chunk319)) D) (S (State.power 775 992 43 1 2) chunk320)) (S (State.power 775 992 41 1 2) chunk321)) D) (S (State.power 775 992 37 1 2) chunk322)) D) D) (E (P (P (S (State.search 24025 30783 37 3) chunk325) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D (E (P D D) D)) D) D) (E (J 51 (P (P (P (P D (E (J 519 D) D)) D) D) (E (J 27459 D) D))) D)) D) (E (J 59 D) D)) (E (J 63 D) D)) D) (E (J 75 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk326 : (State.power 25 31 31 1 3).Closed :=
  checkCertificate_sound cert_chunk326 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk327 : Certificate := (P (P (P (P (P (P (P (P D D) (E (P (P (P D (E D (E (J 81 D) D))) D) D) (E (P (P (P D (E (J 81 D) D)) D) D) D))) (E (P (P (P (P D (E (J 83 D) (E (J 83 D) D))) D) D) (E (J 89 D) (E (J 91 D) D))) (E (P (P (P (P (P D D) (E (J 83 D) D)) D) D) (E (J 91 D) D)) D))) D) (E (P (P (P (P (P (P (P (P D (E D (E (J 85 D) D))) D) (E (J 89 D) (E (J 89 D) D))) D) D) (E (J 97 D) (E (J 99 D) D))) (E (J 101 D) (E (J 103 D) D))) D) (E (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 95 D) (E (J 97 D) D))) D) (E (J 101 D) (E (J 103 D) D))) D) D) (E (J 113 D) (E (J 115 D) D))) (E (J 119 D) (E (J 121 D) D))) D) (E (J 131 D) (E (J 135 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 91 D) D)) D) D) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) (E (J 117 D) D)) (E (J 123 D) D)) D) (E (J 135 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk327 : (State.search 725 930 61 3).Closed :=
  checkCertificate_sound cert_chunk327 _ (by decide +kernel)

end OddValuation17
