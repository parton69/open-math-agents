import OddValuation17.Certificate115

namespace OddValuation17
private abbrev D := Certificate.done
private abbrev E := Certificate.exponent
private abbrev P := Certificate.prime
private abbrev J := Certificate.jump
private abbrev S := Certificate.solved

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk928 : Certificate := (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P D (E (J 63 D) (E (J 65 D) D))) (E (J 65 D) (E (J 67 D) D))) D) D) (E (P (P (P (P D (E (J 65 D) D)) (E (J 67 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E D (E (J 69 D) D))) D) D) (E (J 75 D) (E (J 77 D) D))) (E (J 77 D) (E (J 79 D) D))) D) D) (E (J 91 D) (E (J 95 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 95 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P D D) D) (E (P (P (P (P (P D D) (E (J 65 D) D)) (E (J 69 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) (E (J 81 D) D)) D) D) (E (J 97 D) D)) D) D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk928 : (State.power 155 192 43 1 3).Closed :=
  checkCertificate_sound cert_chunk928 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk929 : Certificate := (P (P (P (P (P (P (P (P (P D (E D (E (P D (E D D)) D))) D) D) (E (P (P (P (P (P D D) (E (J 69 D) (E (J 69 D) D))) (E (J 71 D) (E (J 73 D) D))) D) D) (E (P (P (P (P (P (P D D) D) (E (J 69 D) D)) (E (J 73 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 73 D) D))) D) D) (E (J 81 D) (E (J 83 D) D))) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 101 D) (E (J 105 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 107 D) D)) D) D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 77 D) D)) (E (J 79 D) (E (J 81 D) D))) D) (E (J 85 D) (E (J 87 D) D))) D) D) (E (J 97 D) (E (J 99 D) D))) (E (J 103 D) (E (J 105 D) D))) D) D) (E (J 127 D) (E (J 133 D) D))) D) D) (E (J 183 D) (E (J 199 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 201 D) D)) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk929 : (State.search 6355 8064 43 3).Closed :=
  checkCertificate_sound cert_chunk929 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk930 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P D D) D) (E (P (P (P D (E D D)) D) D) D))) D) D) (E (P (P (P (P D D) (E (P (P (P D (E D D)) D) D) D)) D) D) D))) D) (S (State.power 155 192 43 1 3) chunk928)) (E (S (State.search 6355 8064 43 3) chunk929) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 63 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 71 D) D)) (E (J 73 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 77 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) (E (J 109 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) D)) D) (E (J 89 D) D)) D) D) (E (J 103 D) D)) (E (J 109 D) D)) D) D) (E (J 137 D) D)) D) D) (E (J 203 D) D)) D) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk930 : (State.search 155 192 41 4).Closed :=
  checkCertificate_sound cert_chunk930 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk931 : Certificate := (P (P (P (P (P (P (P (P D (E (P D D) (E (P (P D D) D) D))) (E (P (P (P D D) D) (E (J 71 D) (E (J 73 D) D))) (E (P (P (P D D) D) (E (J 73 D) D)) D))) D) D) (E (P (P (P (P (P (P (P (P D D) (E (J 73 D) (E (J 75 D) D))) D) D) (E (J 83 D) (E (J 85 D) D))) (E (J 87 D) (E (J 89 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 75 D) D)) D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 81 D) D)) (E (J 83 D) (E (J 85 D) D))) D) (E (J 89 D) (E (J 91 D) D))) D) D) (E (J 103 D) (E (J 107 D) D))) (E (J 109 D) (E (J 113 D) D))) D) D) (E (J 139 D) (E (J 145 D) D))) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 109 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk931 : (State.search 5735 7296 47 3).Closed :=
  checkCertificate_sound cert_chunk931 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk932 : Certificate := (P (P (P (S (State.search 5735 7296 47 3) chunk931) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) (E (J 87 D) D)) D) D) (E (J 97 D) (E (J 97 D) D))) (E (J 99 D) (E (J 101 D) D))) D) (E (J 109 D) (E (J 111 D) D))) D) D) (E (J 129 D) (E (J 135 D) D))) (E (J 139 D) (E (J 145 D) D))) D) D) (E (J 189 D) (E (J 203 D) D))) D) D) (E (J 345 D) (E (J 407 D) D))) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 87 D) D)) D) (E (J 91 D) D)) D) D) (E (J 101 D) D)) (E (J 105 D) D)) D) (E (J 115 D) D)) D) D) (E (J 139 D) D)) (E (J 151 D) D)) D) D) (E (J 211 D) D)) D) D) (E (J 421 D) D)) D) D))) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 91 D) D)) D) (E (J 97 D) D)) D) D) (E (J 107 D) (E (J 109 D) D))) (E (J 113 D) (E (J 115 D) D))) D) (E (J 125 D) (E (J 127 D) D))) D) D) (E (J 151 D) (E (J 157 D) D))) (E (J 165 D) (E (J 173 D) D))) D) D) (E (J 241 D) (E (J 263 D) D))) D) D) (E (J 557 D) (E (J 741 D) D))) D)) (E (J 43 (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (J 97 D) D)) D) (E (J 103 D) D)) D) D) (E (J 115 D) D)) (E (J 121 D) D)) D) (E (J 133 D) D)) D) D) (E (J 167 D) D)) (E (J 183 D) D)) D) D) (E (J 279 D) D)) D) D) (E (J 825 D) D)) D)) D)))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk932 : (State.search 5735 7296 41 3).Closed :=
  checkCertificate_sound cert_chunk932 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk933 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E D D)) D) D) (E (J 75 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 85 D) D)) (E (J 89 D) D)) D) (E (J 95 D) D)) D) D) (E (J 111 D) D)) (E (J 119 D) D)) D) D) (E (J 153 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 89 D) D)) D) (E (J 93 D) D)) D) D) (E (J 103 D) D)) (E (J 107 D) D)) D) (E (J 119 D) D)) D) D) (E (J 143 D) D)) (E (J 155 D) D)) D) D) (E (J 219 D) D)) D) D) (E (J 457 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk933 : (State.search 212195 270144 43 3).Closed :=
  checkCertificate_sound cert_chunk933 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk934 : Certificate := (P (P (P (P (P (P D D) D) (E (P (P (P (P D D) (E (P (P (P D (E (J 61 D) D)) D) D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P D (E D D)) D) D) (E (P (P (P (P (P D D) (E (J 67 D) D)) (E (J 71 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 73 D) D)) D) D) (E (J 81 D) D)) (E (J 85 D) D)) D) D) (E (J 101 D) D)) D) D) D)) D) D)) (E (P (P (P (P (P (P (P (P (P D (E (P D (E (J 65 D) D)) D)) D) D) (E (P (P (P (P (P (P D D) D) (E (J 73 D) D)) (E (J 77 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 73 D) D)) D) (E (J 79 D) D)) D) D) (E (J 89 D) D)) (E (J 93 D) D)) D) D) (E (J 113 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) D) (E (J 83 D) D)) (E (J 87 D) D)) D) (E (J 93 D) D)) D) D) (E (J 107 D) D)) (E (J 115 D) D)) D) D) (E (J 147 D) D)) D) D) (E (J 223 D) D)) D) D)) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk934 : (State.search 4805 5958 41 4).Closed :=
  checkCertificate_sound cert_chunk934 _ (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private def cert_chunk935 : Certificate := (P (P (P (P (P (P (P (P (P (P (P D D) (E (P (P D D) D) D)) (E (P (P (P (P D (E (J 69 D) D)) D) D) (E (J 77 D) D)) D)) D) D) (E (P (P (P (P (P (P (P (P (P D (E (J 75 D) D)) D) (E (J 79 D) D)) D) D) (E (J 91 D) D)) (E (J 95 D) D)) D) D) D)) D) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D (E (J 81 D) D)) D) D) (E (J 89 D) D)) (E (J 91 D) D)) D) (E (J 99 D) D)) D) D) (E (J 115 D) D)) (E (J 123 D) D)) D) D) (E (J 161 D) D)) D) D) D)) D) (E (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P (P D D) (E (J 91 D) D)) D) (E (J 95 D) D)) D) D) (E (J 107 D) D)) (E (J 111 D) D)) D) (E (J 123 D) D)) D) D) (E (J 149 D) D)) (E (J 163 D) D)) D) D) (E (J 235 D) D)) D) D) (E (J 527 D) D)) D) D))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem chunk935 : (State.search 177785 226404 43 3).Closed :=
  checkCertificate_sound cert_chunk935 _ (by decide +kernel)

end OddValuation17
