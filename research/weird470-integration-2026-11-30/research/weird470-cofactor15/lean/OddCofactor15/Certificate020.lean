import OddCofactor15.Certificate019
namespace OddCofactor15
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk160 : Certificate := (P (P (P (P (P (P (P (P (P (P D (E (P (P D D) (E (J 77 D) D)) D)) D) (E (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 85 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 85 D) D)) D) D) (E (J 93 D) D)) (E (J 97 D) D)) D) (E (J 105 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 85 D) D)) D) (E (J 89 D) D)) D) D) (E (J 99 D) D)) (E (J 103 D) D)) D) (E (J 113 D) D)) D) D) (E (J 135 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) (E (J 121 D) D)) (E (J 127 D) D)) D) (E (J 143 D) D)) D) D) (E (J 181 D) D)) (E (J 201 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk160 : (State.search 2849 3648 53 3).Closed :=
  checkCertificate_sound cert_chunk160 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk161 : Certificate := (P (P (P (P (P (S (State.search 2849 3648 53 3) chunk160) D) D) (E (J 51 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 105 D) D)) D) (E (J 109 D) D)) D) D) D) (E (J 121 D) D)) D) D) (E (J 133 D) D)) D) (E (J 145 D) D)) D) D) (E (J 171 D) D)) (E (J 183 D) D)) D) (E (J 217 D) D)) D) D) (E (J 317 D) D)) (E (J 383 D) D)) D) D) (E (J 1377 D) D))) D)) D) (E (J 55 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 121 D) D)) D) (E (J 127 D) D)) (E (J 131 D) D)) D) (E (J 137 D) D)) D) D) D) (E (J 159 D) D)) D) D) (E (J 181 D) D)) D) (E (J 203 D) D)) D) D) (E (J 257 D) D)) (E (J 285 D) D)) D) (E (J 375 D) D)) D) D) (E (J 819 D) D)) (E (J 1483 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk161 : (State.search 2849 3648 43 3).Closed :=
  checkCertificate_sound cert_chunk161 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk162 : Certificate := (P (P (P (S (State.search 77 96 43 4) chunk158) (E (P (P (S (State.search 3157 4032 47 3) chunk159) D) (E (J 49 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 101 D) D)) D) D) D) (E (J 113 D) D)) D) D) (E (J 123 D) D)) D) (E (J 133 D) D)) D) D) (E (J 155 D) D)) (E (J 165 D) D)) D) (E (J 191 D) D)) D) D) (E (J 263 D) D)) (E (J 307 D) D)) D) D) (E (J 735 D) D)) D)) D)) D)) D) (E (P (P (S (State.search 2849 3648 43 3) chunk161) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) (E (J 141 D) D)) D) (E (J 149 D) D)) (E (J 153 D) D)) D) (E (J 163 D) D)) D) D) D) (E (J 191 D) D)) D) D) (E (J 227 D) D)) D) (E (J 263 D) D)) D) D) (E (J 361 D) D)) (E (J 419 D) D)) D) (E (J 641 D) D)) D) D) (E (J 8845 D) D))) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk162 : (State.search 77 96 37 4).Closed :=
  checkCertificate_sound cert_chunk162 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk163 : Certificate := (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (P (P (P (P D D) D) (E (J 91 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P D D) (E (J 93 D) D)) D) D) (E (J 101 D) D)) D) (E (J 109 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P D D) (E (J 97 D) D)) D) D) (E (J 105 D) D)) D) (E (J 113 D) D)) D) D) (E (J 127 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) (E (J 125 D) D)) D) D) (E (J 143 D) D)) (E (J 151 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) (E (J 113 D) D)) D) D) D) (E (J 125 D) D)) D) D) (E (J 139 D) D)) D) (E (J 153 D) D)) D) D) (E (J 181 D) D)) (E (J 193 D) D)) D) (E (J 231 D) D)) D) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk163 : (State.search 2387 3072 61 3).Closed :=
  checkCertificate_sound cert_chunk163 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk164 : Certificate := (P (P (P (P (P (P (P (S (State.search 2387 3072 61 3) chunk163) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 111 D) D)) (E (J 115 D) D)) D) (E (J 119 D) D)) D) D) D) (E (J 135 D) D)) D) D) (E (J 151 D) D)) D) (E (J 167 D) D)) D) D) (E (J 201 D) D)) (E (J 217 D) D)) D) (E (J 265 D) D)) D) D) (E (J 429 D) D)) D)) D) D) (E (J 59 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 135 D) D)) D) (E (J 141 D) D)) (E (J 145 D) D)) D) (E (J 155 D) D)) D) D) D) (E (J 181 D) D)) D) D) (E (J 211 D) D)) D) (E (J 243 D) D)) D) D) (E (J 323 D) D)) (E (J 369 D) D)) D) (E (J 531 D) D)) D) D) (E (J 2283 D) D))) D)) D) D) (E (J 69 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 191 D) D)) (E (J 199 D) D)) D) (E (J 213 D) D)) (E (J 223 D) D)) D) (E (J 245 D) D)) D) D) D) (E (J 315 D) D)) D) D) (E (J 423 D) D)) D) (E (J 569 D) D)) D) D) (E (J 1367 D) D)) (E (J 2849 D) D))) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk164 : (State.search 2387 3072 47 3).Closed :=
  checkCertificate_sound cert_chunk164 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk165 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) D) (E (J 99 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D D) D) D) (E (J 105 D) D)) D) D) (E (J 115 D) D)) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 107 D) D)) D) D) D) (E (J 117 D) D)) D) D) (E (J 131 D) D)) D) (E (J 141 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 111 D) D)) D) D) D) (E (J 123 D) D)) D) D) (E (J 137 D) D)) D) (E (J 149 D) D)) D) D) (E (J 177 D) D)) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 117 D) D)) D) (E (J 121 D) D)) D) D) D) (E (J 137 D) D)) D) D) (E (J 155 D) D)) D) (E (J 171 D) D)) D) D) (E (J 207 D) D)) (E (J 225 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk165 : (State.search 2233 2880 67 3).Closed :=
  checkCertificate_sound cert_chunk165 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk166 : Certificate := (P (P (P (P (P (P (P (S (State.search 2233 2880 67 3) chunk165) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 137 D) D)) (E (J 139 D) D)) D) (E (J 149 D) D)) D) D) D) (E (J 171 D) D)) D) D) (E (J 199 D) D)) D) (E (J 227 D) D)) D) D) (E (J 297 D) D)) (E (J 333 D) D)) D) (E (J 461 D) D)) D) D) D)) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 147 D) D)) (E (J 151 D) D)) D) (E (J 161 D) D)) D) D) D) (E (J 189 D) D)) D) D) (E (J 223 D) D)) D) (E (J 259 D) D)) D) D) (E (J 353 D) D)) (E (J 409 D) D)) D) (E (J 619 D) D)) D) D) (E (J 5875 D) D)) D)) D) D) (E (J 67 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 185 D) D)) (E (J 191 D) D)) D) (E (J 205 D) D)) (E (J 213 D) D)) D) (E (J 233 D) D)) D) D) D) (E (J 297 D) D)) D) D) (E (J 389 D) D)) D) (E (J 507 D) D)) D) D) (E (J 1063 D) D)) (E (J 1787 D) D)) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk166 : (State.search 2233 2880 53 3).Closed :=
  checkCertificate_sound cert_chunk166 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk167 : Certificate := (P (P (P (P (S (State.search 77 96 37 4) chunk162) D) D) (E (P (P (P (P (P (P (P (S (State.search 2387 3072 47 3) chunk164) D) (E (J 79 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 279 D) D)) D) (E (J 305 D) D)) (E (J 323 D) D)) D) (E (J 365 D) D)) (E (J 391 D) D)) D) (E (J 465 D) D)) D) D) D) (E (J 813 D) D)) D) D) (E (J 2353 D) D)) D)) D)) (E (J 87 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 403 D) D)) D) (E (J 463 D) D)) (E (J 501 D) D)) D) (E (J 613 D) D)) (E (J 693 D) D)) D) (E (J 965 D) D)) D) D) D) (E (J 8345 D) D))) D)) D) (E (J 113 (P (P (P (P D D) D) D) D)) D)) D) D) (E (P (P D D) D) D))) (E (P (P (P (P (P (P (P (P (P (P (P (S (State.search 2233 2880 53 3) chunk166) D) D) (E (J 81 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 295 D) D)) D) (E (J 327 D) D)) (E (J 347 D) D)) D) (E (J 395 D) D)) (E (J 429 D) D)) D) (E (J 519 D) D)) D) D) D) (E (J 989 D) D)) D) D) (E (J 4803 D) D))) D)) D) (E (J 97 (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 695 D) D)) D) (E (J 895 D) D)) (E (J 1057 D) D)) D) (E (J 1705 D) D)) (E (J 2525 D) D)) D)) D)) (E (J 107 (P (P (P (P (P (P D D) D) D) (E (J 3033 D) D)) D) (E (J 128439 D) D))) D)) D) (E (J 151 D) D)) D) D) (E (J 671 D) (E (J 2075 D) D))) (E (P (P (P (P D (E (J 183 D) D)) D) D) (E (J 2937 D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk167 : (State.search 77 96 29 4).Closed :=
  checkCertificate_sound cert_chunk167 _ (by decide +kernel)

end OddCofactor15
